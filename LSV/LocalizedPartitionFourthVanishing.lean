import LSV.LocalizedPartitionVarianceBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- A vanishing pathwise increment modulus and an L² budget for quadratic
sums imply vanishing accumulated fourth moments. This is the uniform
integrability argument needed for continuous martingales; it does not assume
a fourth-moment rate for individual increments. -/
theorem fourth_partition_vanishes_of_modulus {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (X:ℕ→ℕ→Ω→ℝ) (N:ℕ→ℕ)
    (ε:ℕ→Ω→ℝ) (B C:ℝ) (hB:0≤B) (hC:0≤C)
    (hX:∀n k,MemLp (fun ω=>(X n k ω)^2) 2 μ)
    (hε:∀n,AEStronglyMeasurable (ε n) μ)
    (hεb:∀n,∀ᵐω∂μ,|ε n ω|≤B)
    (hεlim:∀ᵐω∂μ,Tendsto (fun n=>ε n ω) atTop (𝓝 0))
    (hmod:∀n,∀ᵐω∂μ,∀k<N n,|X n k ω|≤|ε n ω|)
    (hQ:∀n,(∫ω,(∑k∈Finset.range (N n),(X n k ω)^2)^2 ∂μ)≤C) :
    Tendsto (fun n=>∑k∈Finset.range (N n),∫ω,(X n k ω)^4 ∂μ) atTop (𝓝 0) := by
  let Q:=fun n ω=>∑k∈Finset.range (N n),(X n k ω)^2
  have hQ2 (n):MemLp (Q n) 2 μ:=memLp_finsetSum _ (fun k _=>hX n k)
  have h4 (n k):Integrable (fun ω=>(X n k ω)^4) μ:=by
    simpa only [←pow_mul] using (hX n k).integrable_sq
  have hε2 (n):MemLp (fun ω=>(ε n ω)^2) 2 μ:=
    MemLp.of_bound ((hε n).pow 2) (B^2) (by
      filter_upwards [hεb n] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hlim:Tendsto (fun n=>∫ω,(ε n ω)^4 ∂μ) atTop (𝓝 0) := by
    have hh:=tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun n ω=>(ε n ω)^4) (f:=fun _=>(0:ℝ)) (fun _=>B^4)
      (fun n=>(hε n).pow 4) (integrable_const _)
      (fun n=>(hεb n).mono (fun ω hω=>by
        rw [Real.norm_of_nonneg (by positivity)]
        have hh:=pow_le_pow_left₀ (abs_nonneg _) hω 4
        rw [←abs_pow,abs_of_nonneg (by positivity)] at hh
        exact hh))
      (hεlim.mono (fun ω hω=>by simpa using hω.pow 4))
    simpa only [integral_zero] using hh
  have hup (n):(∑k∈Finset.range (N n),∫ω,(X n k ω)^4 ∂μ)≤
      Real.sqrt (∫ω,(ε n ω)^4 ∂μ)*Real.sqrt C := by
    have hprod:Integrable (fun ω=>(ε n ω)^2*Q n ω) μ:=(hε2 n).integrable_mul (hQ2 n)
    have hp:(∫ω,∑k∈Finset.range (N n),(X n k ω)^4 ∂μ)≤
        ∫ω,(ε n ω)^2*Q n ω ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun k _=>h4 n k)) hprod
      filter_upwards [hmod n] with ω hω
      dsimp only [Q]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hx:=hω k (Finset.mem_range.mp hk)
      have hs:(X n k ω)^2≤(ε n ω)^2:=by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
      nlinarith [sq_nonneg (X n k ω)]
    rw [integral_finsetSum _ (fun k _=>h4 n k)] at hp
    have habs:(∫ω,(ε n ω)^2*Q n ω ∂μ)≤
        Real.sqrt (∫ω,(ε n ω)^4 ∂μ)*Real.sqrt (∫ω,(Q n ω)^2 ∂μ) := by
      have hh:=integral_abs_mul_le_sqrt μ (fun ω=>(ε n ω)^2) (Q n) (hε2 n) (hQ2 n)
      have hq (ω):|Q n ω|=Q n ω:=abs_of_nonneg (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
      simpa only [abs_pow, sq_abs, hq, ←pow_mul, Nat.reduceMul] using hh
    exact hp.trans (habs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQ n)) (Real.sqrt_nonneg _)))
  have hl:Tendsto (fun n=>Real.sqrt (∫ω,(ε n ω)^4 ∂μ)*Real.sqrt C) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul,Function.comp_def] using (Real.continuous_sqrt.tendsto _ |>.comp hlim).mul_const (Real.sqrt C)
  exact squeeze_zero (fun n=>Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>by positivity))) hup hl

/-- Conditional variance control supplies the quadratic-sum L² budget
required above, using only a uniform bound on increments. -/
theorem conditional_variance_partition_fourth_vanishes {Ω ι:Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω)) (τ:ℕ→ℕ→ι)
    (hτ:∀n,Monotone (τ n)) (X:ℕ→ℕ→Ω→ℝ) (N:ℕ→ℕ) (δ:ℕ→ℕ→ℝ)
    (hδ:∀n k,0≤δ n k) (D B:ℝ) (hD:0≤D) (hB:0≤B)
    (hd:∀n,(∑k∈Finset.range (N n),δ n k)≤D)
    (hX:∀n k,MemLp (fun ω=>(X n k ω)^2) 2 μ)
    (ha:∀n k,StronglyMeasurable[ℱ (τ n (k+1))] (X n k))
    (hv:∀n k,μ[(fun ω=>(X n k ω)^2)|ℱ (τ n k)]≤ᵐ[μ]fun _=>δ n k)
    (ε:ℕ→Ω→ℝ) (hε:∀n,AEStronglyMeasurable (ε n) μ)
    (hεb:∀n,∀ᵐω∂μ,|ε n ω|≤B)
    (hεlim:∀ᵐω∂μ,Tendsto (fun n=>ε n ω) atTop (𝓝 0))
    (hmod:∀n,∀ᵐω∂μ,∀k<N n,|X n k ω|≤|ε n ω|) :
    Tendsto (fun n=>∑k∈Finset.range (N n),∫ω,(X n k ω)^4 ∂μ) atTop (𝓝 0) := by
  apply fourth_partition_vanishes_of_modulus μ X N ε B (B^2*D+D^2) hB (by positivity)
    hX hε hεb hεlim hmod
  intro n
  have hb:=quadratic_partition_second_moment_bound μ ℱ (τ n) (hτ n) (X n) (δ n)
    (hδ n) (hX n) (ha n) (hv n) (N n)
  have hx (k): (∫ω,(X n k ω)^2 ∂μ)≤δ n k := by
    have hh:=conditional_variance_weighted_bound μ (ℱ (τ n k)) (ℱ.le _) (X n k) (fun _=>1)
      (δ n k) ((hX n k).integrable (by norm_num)) stronglyMeasurable_const (integrable_const _)
      (ae_of_all _ (fun _=>by norm_num)) (by simpa using (hX n k).integrable (by norm_num)) (hv n k)
    simpa using hh
  have h4 (k) (hk:k<N n):(∫ω,(X n k ω)^4 ∂μ)≤B^2*δ n k := by
    have hi:Integrable (fun ω=>(X n k ω)^4) μ:=by simpa only [←pow_mul] using (hX n k).integrable_sq
    have hh:(∫ω,(X n k ω)^4 ∂μ)≤∫ω,B^2*(X n k ω)^2 ∂μ := by
      apply integral_mono_ae hi ((hX n k).integrable (by norm_num) |>.const_mul _)
      filter_upwards [hmod n,hεb n] with ω hm he
      have hb:|X n k ω|≤B:=(hm k hk).trans he
      have hs:(X n k ω)^2≤B^2:=by nlinarith [sq_abs (X n k ω),abs_nonneg (X n k ω)]
      nlinarith [sq_nonneg (X n k ω)]
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hx k) (sq_nonneg _))
  have hsum:(∑k∈Finset.range (N n),∫ω,(X n k ω)^4 ∂μ)≤B^2*D := by
    calc
      _≤∑k∈Finset.range (N n),B^2*δ n k:=Finset.sum_le_sum (fun k hk=>h4 k (Finset.mem_range.mp hk))
      _=B^2*(∑k∈Finset.range (N n),δ n k):=(Finset.mul_sum _ _ _).symm
      _≤B^2*D:=mul_le_mul_of_nonneg_left (hd n) (sq_nonneg _)
  have hs:0≤∑k∈Finset.range (N n),δ n k:=Finset.sum_nonneg (fun k _=>hδ n k)
  nlinarith [hd n]

end
end LSV
