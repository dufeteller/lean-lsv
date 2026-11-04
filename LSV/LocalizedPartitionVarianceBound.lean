import LSV.QuadraticPartitionOrthogonality
import LSV.MartingaleCharacteristicMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- A conditional second-moment upper bound can be tested against an
unbounded nonnegative past observation, provided the displayed product is
integrable. No fourth-moment estimate is used in this step. -/
theorem conditional_variance_weighted_bound {Ω:Type*} [m0:MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (m:MeasurableSpace Ω) (hm:m≤m0)
    (X H:Ω→ℝ) (δ:ℝ) (hX:Integrable (fun ω=>(X ω)^2) μ)
    (hH:StronglyMeasurable[m] H) (hHi:Integrable H μ)
    (hH0:∀ᵐω∂μ,0≤H ω) (hprod:Integrable (fun ω=>H ω*(X ω)^2) μ)
    (hcond:μ[(fun ω=>(X ω)^2)|m]≤ᵐ[μ]fun _=>δ) :
    (∫ω,H ω*(X ω)^2 ∂μ)≤δ*(∫ω,H ω ∂μ) := by
  have hp:=condExp_mul_of_stronglyMeasurable_left hH hprod hX
  have hi:Integrable (fun ω=>H ω*μ[(fun ω=>(X ω)^2)|m] ω) μ :=
    integrable_condExp.congr hp
  calc
    _=∫ω,H ω*μ[(fun ω=>(X ω)^2)|m] ω ∂μ := by
      rw [←integral_condExp hm]
      exact integral_congr_ae hp
    _≤∫ω,H ω*δ ∂μ:=integral_mono_ae hi (hHi.mul_const δ) (by
      filter_upwards [hH0,hcond] with ω h0 hc
      exact mul_le_mul_of_nonneg_left hc h0)
    _=δ*(∫ω,H ω ∂μ):=by rw [integral_mul_const];ring

/-- A Lipschitz increasing compensator gives the true conditional variance
bound of each increment. This applies in particular to t∧σ, so stopping
preserves the estimate without a bound on the stopping time away from T. -/
theorem martingale_increment_conditional_variance_le {Ω ι:Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω)) (M A:ι→Ω→ℝ)
    (hM:Martingale M ℱ μ) (hQ:Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hM2:∀t,MemLp (M t) 2 μ) (s t:ι) (hst:s≤t) (δ:ℝ)
    (hA:∀ᵐω∂μ,A t ω-A s ω≤δ) :
    μ[(fun ω=>(M t ω-M s ω)^2)|ℱ s]≤ᵐ[μ]fun _=>δ := by
  have hAi (u:ι):Integrable (A u) μ := by
    convert (hM2 u).integrable_sq.sub (hQ.integrable u) using 1
    funext ω;dsimp only [Pi.sub_apply];ring
  have hzero:=martingale_quadratic_increment_condExp_zero μ ℱ M A hM hQ hM2 s t hst
  have hsub:=condExp_sub ((hM2 t).sub (hM2 s)).integrable_sq ((hAi t).sub (hAi s)) (m:=ℱ s)
  have hbound:=condExp_mono ((hAi t).sub (hAi s)) (integrable_const δ) hA (m:=ℱ s)
  have hconst:μ[(fun _ω:Ω=>δ)|ℱ s]=ᵐ[μ]fun _=>δ:=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) stronglyMeasurable_const (integrable_const δ))
  filter_upwards [hzero,hsub,hbound,hconst] with ω hz hs hb hc
  change μ[(fun ω=>(M t ω-M s ω)^2-(A t ω-A s ω))|ℱ s] ω=
    μ[(fun ω=>(M t ω-M s ω)^2)|ℱ s] ω-μ[(fun ω=>A t ω-A s ω)|ℱ s] ω at hs
  change μ[(fun ω=>A t ω-A s ω)|ℱ s] ω≤μ[(fun _ω:Ω=>δ)|ℱ s] ω at hb
  rw [hc] at hb
  linarith

/-- The second moment of a quadratic partition sum is bounded by its
fourth-power diagonal plus the square of the deterministic variance budget.
The mixed terms are controlled by the actual conditional variance bounds. -/
theorem quadratic_partition_second_moment_bound {Ω ι:Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω)) (τ:ℕ→ι) (hτ:Monotone τ)
    (X:ℕ→Ω→ℝ) (δ:ℕ→ℝ) (hδ:∀k,0≤δ k)
    (hX:∀k,MemLp (fun ω=>(X k ω)^2) 2 μ)
    (ha:∀k,StronglyMeasurable[ℱ (τ (k+1))] (X k))
    (hv:∀k,μ[(fun ω=>(X k ω)^2)|ℱ (τ k)]≤ᵐ[μ]fun _=>δ k)
    (N:ℕ) :
    (∫ω,(∑k∈Finset.range N,(X k ω)^2)^2 ∂μ)≤
      (∑k∈Finset.range N,∫ω,(X k ω)^4 ∂μ)+(∑k∈Finset.range N,δ k)^2 := by
  have hxi (k:ℕ):Integrable (fun ω=>(X k ω)^2) μ:=(hX k).integrable (by norm_num)
  have hxb (k:ℕ):(∫ω,(X k ω)^2 ∂μ)≤δ k := by
    have hh:=conditional_variance_weighted_bound μ (ℱ (τ k)) (ℱ.le _) (X k) (fun _=>1)
      (δ k) (hxi k) stronglyMeasurable_const (integrable_const _)
      (ae_of_all _ (fun _=>by norm_num)) (by simpa using hxi k) (hv k)
    simpa using hh
  induction N with
  | zero=>simp
  | succ N ih=>
    let Q:=fun ω=>∑k∈Finset.range N,(X k ω)^2
    have hQ2:MemLp Q 2 μ:=memLp_finsetSum _ (fun k _=>hX k)
    have hQa:StronglyMeasurable[ℱ (τ N)] Q := by
      apply Finset.stronglyMeasurable_fun_sum
      intro k hk
      exact ((ha k).mono (ℱ.mono (hτ (show k+1≤N by simpa using Finset.mem_range.mp hk)))).pow 2
    have hQ0 (ω):0≤Q ω:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hQi:Integrable Q μ:=hQ2.integrable (by norm_num)
    have hQb:(∫ω,Q ω ∂μ)≤∑k∈Finset.range N,δ k := by
      rw [show Q=(fun ω=>∑k∈Finset.range N,(X k ω)^2) from rfl,
        integral_finsetSum _ (fun k _=>hxi k)]
      exact Finset.sum_le_sum (fun k _=>hxb k)
    have hprod:Integrable (fun ω=>Q ω*(X N ω)^2) μ:=hQ2.integrable_mul (hX N)
    have hcross: (∫ω,Q ω*(X N ω)^2 ∂μ)≤δ N*(∑k∈Finset.range N,δ k) :=
      (conditional_variance_weighted_bound μ (ℱ (τ N)) (ℱ.le _) (X N) Q (δ N)
        (hxi N) hQa hQi (ae_of_all _ hQ0) hprod (hv N)).trans
          (mul_le_mul_of_nonneg_left hQb (hδ N))
    have h4:Integrable (fun ω=>(X N ω)^4) μ:=by
      simpa only [←pow_mul] using (hX N).integrable_sq
    have he:(∫ω,(∑k∈Finset.range (N+1),(X k ω)^2)^2 ∂μ)=
        (∫ω,(Q ω)^2 ∂μ)+2*(∫ω,Q ω*(X N ω)^2 ∂μ)+(∫ω,(X N ω)^4 ∂μ) := by
      have hp:(fun ω=>(∑k∈Finset.range (N+1),(X k ω)^2)^2)=
          (fun ω=>(Q ω)^2+2*(Q ω*(X N ω)^2)+(X N ω)^4):=by
        funext ω;rw [Finset.sum_range_succ];dsimp only [Q];ring
      have hh:=integral_add (hQ2.integrable_sq.add (hprod.const_mul 2)) h4
      dsimp only [Pi.add_apply] at hh
      rw [hp,hh,integral_add hQ2.integrable_sq (hprod.const_mul 2),integral_const_mul]
    rw [he]
    simp only [Finset.sum_range_succ]
    change (∫ω,(Q ω)^2 ∂μ)≤_ at ih
    change (∫ω,(Q ω)^2 ∂μ)+2*(∫ω,Q ω*(X N ω)^2 ∂μ)+(∫ω,(X N ω)^4 ∂μ) ≤
      ((∑k∈Finset.range N,∫ω,(X k ω)^4 ∂μ)+(∫ω,(X N ω)^4 ∂μ))+
      ((∑k∈Finset.range N,δ k)+δ N)^2
    nlinarith only [ih,hcross,sq_nonneg (δ N)]

end
end LSV
