import LSV.LocalizedContinuousFourthPartitions
import LSV.FourthMomentAddition

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- The conditional variance estimate controls the mixed quadratic term in
the fourth-power expansion. The remaining fourth power is retained exactly,
so it can vanish after summation over a fine continuous-path partition. -/
theorem fourth_moment_add_conditional_variance_bound {Ω:Type*} [m0:MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (m:MeasurableSpace Ω) (hm:m≤m0)
    (S X:Ω→ℝ) (hS:StronglyMeasurable[m] S) (hX:AEStronglyMeasurable[m0] X μ)
    (hSi:Integrable (fun ω=>(S ω)^4) μ) (hXi:Integrable (fun ω=>(X ω)^4) μ)
    (hX1:Integrable X μ) (hzero:μ[X|m]=ᵐ[μ]fun _=>0)
    (δ D:ℝ) (hδ:0≤δ)
    (hv:μ[(fun ω=>(X ω)^2)|m]≤ᵐ[μ]fun _=>δ)
    (hsecond:(∫ω,(S ω)^2 ∂μ)≤D) :
    (∫ω,(S ω+X ω)^4 ∂μ)≤(∫ω,(S ω)^4 ∂μ)+8*δ*D+3*(∫ω,(X ω)^4 ∂μ) := by
  letI:MeasurableSpace Ω:=m0
  have hS0: AEStronglyMeasurable[m0] S μ := (hS.mono hm).aestronglyMeasurable
  have hS2:MemLp (fun ω=>(S ω)^2) 2 μ:=
    (memLp_two_iff_integrable_sq (hS0.pow 2)).mpr (by simpa only [Pi.pow_apply,←pow_mul] using hSi)
  have hX2:MemLp (fun ω=>(X ω)^2) 2 μ:=
    (memLp_two_iff_integrable_sq (hX.pow 2)).mpr (by simpa only [Pi.pow_apply,←pow_mul] using hXi)
  have hxy:Integrable (fun ω=>(S ω)^2*(X ω)^2) μ:=hS2.integrable_mul hX2
  have hc:=integrable_cubic_mul_of_fourth μ S X hS0 hX hSi hXi
  have hz:=integral_cubic_mul_zero_of_condExp μ m hm S X hS hX hX1 hSi hXi hzero
  have hi:Integrable (fun ω=>(S ω+X ω)^4) μ := by
    apply ((hSi.add hXi).const_mul 8).mono' ((hS0.add hX).pow 4)
    exact ae_of_all _ (fun ω=>by
      dsimp only [Pi.pow_apply,Pi.add_apply]
      rw [Real.norm_of_nonneg (show 0≤(S ω+X ω)^4 by positivity)]
      exact fourth_add_bound _ _)
  have he:=integral_mono_ae hi (((hSi.add (hc.const_mul 4)).add (hxy.const_mul 8)).add (hXi.const_mul 3))
    (ae_of_all _ (fun ω=>show (S ω+X ω)^4≤(S ω)^4+4*((S ω)^3*X ω)+
      8*((S ω)^2*(X ω)^2)+3*(X ω)^4 by nlinarith [sq_nonneg (X ω*(S ω-X ω))]))
  simp only [Pi.add_apply] at he
  have hi1:Integrable (fun ω=>(S ω)^4+4*((S ω)^3*X ω)) μ:=hSi.add (hc.const_mul 4)
  have hi2:Integrable (fun ω=>(S ω)^4+4*((S ω)^3*X ω)+8*((S ω)^2*(X ω)^2)) μ:=hi1.add (hxy.const_mul 8)
  rw [integral_add hi2 (hXi.const_mul 3),integral_add hi1 (hxy.const_mul 8),
    integral_add hSi (hc.const_mul 4)] at he
  simp only [integral_const_mul,hz,mul_zero,add_zero] at he
  have hb:=conditional_variance_weighted_bound μ m hm X (fun ω=>(S ω)^2) δ
    (hX2.integrable (by norm_num)) (hS.pow 2) (hS2.integrable (by norm_num))
    (ae_of_all _ (fun _=>sq_nonneg _)) hxy hv
  have hb':(∫ω,(S ω)^2*(X ω)^2 ∂μ)≤δ*D:=
    hb.trans (mul_le_mul_of_nonneg_left hsecond hδ)
  nlinarith

/-- A finite partition bound retaining the sum of fourth powers of the
increments. These powers will be shown to vanish by continuity; no rate is
postulated for them. -/
theorem martingale_fourth_partition_bound {Ω ι:Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω)) (M:ι→Ω→ℝ)
    (hM:Martingale M ℱ μ) (hM4:∀t,Integrable (fun ω=>(M t ω)^4) μ)
    (τ:ℕ→ι) (hτ:Monotone τ) (δ:ℕ→ℝ) (hδ:∀k,0≤δ k)
    (hv:∀k,μ[(fun ω=>(M (τ (k+1)) ω-M (τ k) ω)^2)|ℱ (τ k)]≤ᵐ[μ]fun _=>δ k)
    (D:ℝ) (hspan:∀k,(∫ω,(M (τ k) ω-M (τ 0) ω)^2 ∂μ)≤D) (N:ℕ) :
    (∫ω,(M (τ N) ω-M (τ 0) ω)^4 ∂μ)≤
      8*D*(∑k∈Finset.range N,δ k)+3*(∑k∈Finset.range N,∫ω,(M (τ (k+1)) ω-M (τ k) ω)^4 ∂μ) := by
  have hd (s t:ι):Integrable (fun ω=>(M t ω-M s ω)^4) μ := by
    apply (((hM4 t).add (hM4 s)).const_mul 8).mono'
      (((hM.integrable t).aestronglyMeasurable.sub (hM.integrable s).aestronglyMeasurable).pow 4)
    exact ae_of_all _ (fun ω=>by
      dsimp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
      rw [Real.norm_of_nonneg (show 0≤(M t ω-M s ω)^4 by positivity)]
      convert fourth_add_bound (M t ω) (-M s ω) using 1 <;> ring)
  induction N with
  | zero=>simp
  | succ N ih=>
    have hs:StronglyMeasurable[ℱ (τ N)] (fun ω=>M (τ N) ω-M (τ 0) ω):=
      (hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ (Nat.zero_le _))))
    have hz:=martingale_increment_condExp_zero μ ℱ M hM (τ N) (τ (N+1)) (hτ (Nat.le_succ _))
    have hi:Integrable (fun ω=>M (τ (N+1)) ω-M (τ N) ω) μ:=(hM.integrable _).sub (hM.integrable _)
    have hh:=fourth_moment_add_conditional_variance_bound μ (ℱ (τ N)) (ℱ.le _)
      (fun ω=>M (τ N) ω-M (τ 0) ω) (fun ω=>M (τ (N+1)) ω-M (τ N) ω)
      hs hi.aestronglyMeasurable (hd _ _) (hd _ _) hi hz (δ N) D (hδ N) (hv N) (hspan N)
    have he:(fun ω=>(M (τ N) ω-M (τ 0) ω+(M (τ (N+1)) ω-M (τ N) ω))^4)=
        (fun ω=>(M (τ (N+1)) ω-M (τ 0) ω)^4):=by funext ω;congr 1;ring
    rw [he] at hh
    simp only [Finset.sum_range_succ]
    nlinarith

/-- Every bounded continuous martingale whose quadratic compensator has
increments bounded by elapsed time has a uniform fourth-increment budget.
The constant eight is sufficient for the later characteristic-function proof. -/
theorem bounded_continuous_martingale_fourth_bound
    {Ω:Type*} [MeasurableSpace Ω] (T:ℝ) (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) T) (inferInstance:MeasurableSpace Ω))
    (M A:Icc (0:ℝ) T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hQ:Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hA:∀s t:Icc (0:ℝ) T,s≤t→∀ᵐω∂μ,A t ω-A s ω≤t.1-s.1)
    (hc:∀ᵐω∂μ,Continuous (M · ω)) (R:ℝ) (hR:0≤R)
    (hb:∀ᵐω∂μ,∀t,|M t ω|≤R)
    (s t:Icc (0:ℝ) T) (hst:s≤t) :
    Integrable (fun ω=>(M t ω-M s ω)^4) μ ∧
    (∫ω,(M t ω-M s ω)^4 ∂μ)≤8*(t.1-s.1)^2 := by
  have hM2 (u):MemLp (M u) 2 μ:=MemLp.of_bound
    (hM.integrable u).aestronglyMeasurable R
      (hb.mono (fun ω hω=>by rw [Real.norm_eq_abs];exact hω u))
  have hM4 (u):Integrable (fun ω=>(M u ω)^4) μ := by
    apply (integrable_const (R^4)).mono' ((hM.integrable u).aestronglyMeasurable.pow 4)
    filter_upwards [hb] with ω hω
    dsimp only [Pi.pow_apply]
    rw [Real.norm_of_nonneg (show 0≤(M u ω)^4 by positivity)]
    have hh:=pow_le_pow_left₀ (abs_nonneg _) (hω u) 4
    rw [←abs_pow,abs_of_nonneg (by positivity)] at hh
    exact hh
  have hi:Integrable (fun ω=>(M t ω-M s ω)^4) μ := by
    apply (((hM4 t).add (hM4 s)).const_mul 8).mono'
      (((hM.integrable t).aestronglyMeasurable.sub (hM.integrable s).aestronglyMeasurable).pow 4)
    filter_upwards [] with ω
    dsimp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
    rw [Real.norm_of_nonneg (show 0≤(M t ω-M s ω)^4 by positivity)]
    convert fourth_add_bound (M t ω) (-M s ω) using 1 <;> ring
  refine ⟨hi,?_⟩
  let F:=fun n=>∑k∈Finset.range (n+1),∫ω,
    (M (uniformIntervalSubdivision s t hst n (k+1)) ω-M (uniformIntervalSubdivision s t hst n k) ω)^4 ∂μ
  have hF:Tendsto F atTop (𝓝 0):=
    bounded_continuous_martingale_fourth_partitions T μ ℱ M A hM hQ hA hc R hR hb s t hst
  have hbound (n):(∫ω,(M t ω-M s ω)^4 ∂μ)≤8*(t.1-s.1)^2+3*F n := by
    let τ:=uniformIntervalSubdivision s t hst n
    let δ:=fun k=>(τ (k+1)).1-(τ k).1
    have hτ:Monotone τ:=uniformIntervalSubdivision_monotone s t hst n
    have hv (k):μ[(fun ω=>(M (τ (k+1)) ω-M (τ k) ω)^2)|ℱ (τ k)]≤ᵐ[μ]fun _=>δ k:=
      martingale_increment_conditional_variance_le μ ℱ M A hM hQ hM2 _ _ (hτ (Nat.le_succ _)) _
        (hA _ _ (hτ (Nat.le_succ _)))
    have hspan (k):(∫ω,(M (τ k) ω-M (τ 0) ω)^2 ∂μ)≤t.1-s.1 := by
      have hh:=martingale_increment_conditional_variance_le μ ℱ M A hM hQ hM2 _ _
        (hτ (Nat.zero_le _)) ((τ k).1-(τ 0).1) (hA _ _ (hτ (Nat.zero_le _)))
      have he:=conditional_variance_weighted_bound μ (ℱ (τ 0)) (ℱ.le _) _ (fun _=>1) _
        ((hM2 _).sub (hM2 _)).integrable_sq stronglyMeasurable_const (integrable_const _)
        (ae_of_all _ (fun _=>by norm_num)) (by simpa using ((hM2 (τ k)).sub (hM2 (τ 0))).integrable_sq) hh
      have he':(∫ω,(M (τ k) ω-M (τ 0) ω)^2 ∂μ)≤(τ k).1-(τ 0).1:=by simpa using he
      apply he'.trans
      rw [show τ 0=s from uniformIntervalSubdivision_zero s t hst n]
      have hk:τ k≤t := by
        change s.1+(min k (n+1):ℕ)*((t.1-s.1)/((n:ℝ)+1))≤t.1
        have hh:=mul_le_mul_of_nonneg_right
          (show ((min k (n+1):ℕ):ℝ)≤(n:ℝ)+1 by exact_mod_cast Nat.min_le_right k (n+1))
          (show 0≤(t.1-s.1)/((n:ℝ)+1) from div_nonneg (sub_nonneg.mpr hst) (by positivity))
        have he:((n:ℝ)+1)*((t.1-s.1)/((n:ℝ)+1))=t.1-s.1:=by field_simp
        rw [he] at hh;linarith
      exact sub_le_sub_right (show (τ k).1≤t.1 from hk) _
    have hh:=martingale_fourth_partition_bound μ ℱ M hM hM4 τ hτ δ
      (fun k=>sub_nonneg.mpr (hτ (Nat.le_succ _))) hv (t.1-s.1) hspan (n+1)
    have hτ0:τ 0=s:=uniformIntervalSubdivision_zero s t hst n
    have hτN:τ (n+1)=t:=uniformIntervalSubdivision_end s t hst n
    have hd:(∑k∈Finset.range (n+1),δ k)=t.1-s.1:=by
      rw [show (∑k∈Finset.range (n+1),δ k)=(τ (n+1)).1-(τ 0).1 from
        Finset.sum_range_sub (fun k=>(τ k).1) (n+1)]
      rw [hτN,hτ0]
    rw [hτN,hτ0,hd] at hh
    convert hh using 1 <;> dsimp only [F,τ] <;> ring
  have hl:Tendsto (fun n=>8*(t.1-s.1)^2+3*F n) atTop (𝓝 (8*(t.1-s.1)^2)):=by
    simpa using tendsto_const_nhds.add (hF.const_mul 3)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl (Filter.Eventually.of_forall hbound)

end
end LSV
