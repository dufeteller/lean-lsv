import LSV.ElementaryIntegralRefinement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- A bounded predictable transform is an L2 contraction up to its bound.
No representation or compensator of the driving martingale is required. -/
theorem elementaryMartingaleIntegral_L2_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t,MemLp (M t) 2 μ)
    (τ : ℕ → ι) (hτ : Monotone τ) (H : ℕ → Ω → ℝ) (N : ℕ)
    (hH : ∀ k<N,StronglyMeasurable[ℱ (τ k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k<N,∀ ω,|H k ω|≤C) :
    (∫ ω,(elementaryMartingaleIntegral M τ H N ω)^2 ∂μ)≤
      C^2*(∫ ω,(M (τ N) ω-M (τ 0) ω)^2 ∂μ) := by
  let X := fun k ω => M (τ (k+1)) ω-M (τ k) ω
  let Y := fun k ω => H k ω*X k ω
  have hX (k) : MemLp (X k) 2 μ := (hM2 _).sub (hM2 _)
  have hY (k) (hk : k<N) : MemLp (Y k) 2 μ := memLp_two_bounded_mul μ _ _ (hX k)
    ((hH k hk).mono (ℱ.le _)).aestronglyMeasurable C (hb k hk)
  have hXa (k) : StronglyMeasurable[ℱ (τ (k+1))] (X k) :=
    (hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ (Nat.le_succ k))))
  have hYa (k) (hk : k<N) : StronglyMeasurable[ℱ (τ (k+1))] (Y k) :=
    ((hH k hk).mono (ℱ.mono (hτ (Nat.le_succ k)))).mul (hXa k)
  have hXz (k) : condExp (ℱ (τ k)) μ (X k)=ᵐ[μ] (fun _ => 0) :=
    martingale_increment_condExp_zero μ ℱ M hM _ _ (hτ (Nat.le_succ k))
  have hYz (k) (hk : k<N) : condExp (ℱ (τ k)) μ (Y k)=ᵐ[μ] (fun _ => 0) :=
    martingale_bounded_increment_condExp μ ℱ M hM hM2 _ _ (hτ (Nat.le_succ k))
      (H k) (hH k hk) C (hb k hk)
  have hx := integral_sq_sum_of_orthogonal μ X N (fun k _ => hX k)
    (conditional_zero_partition_orthogonal μ ℱ τ hτ X N (fun k _ => hX k)
      (fun k _ => hXa k) (fun k _ => hXz k))
  have hy := integral_sq_sum_of_orthogonal μ Y N hY
    (conditional_zero_partition_orthogonal μ ℱ τ hτ Y N hY hYa hYz)
  have htel (ω) : (∑ k∈Finset.range N,X k ω)=M (τ N) ω-M (τ 0) ω :=
    Finset.sum_range_sub (fun k => M (τ k) ω) N
  simp_rw [htel] at hx
  change (∫ ω,(∑ k∈Finset.range N,Y k ω)^2 ∂μ)≤_
  rw [hy,hx,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [← integral_const_mul]
  apply integral_mono (hY k hkn).integrable_sq ((hX k).integrable_sq.const_mul (C^2))
  intro ω
  dsimp [Y]
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hb k hkn ω)

/-- The same estimate at an arbitrary time, including times inside cells. -/
theorem elementaryMartingaleProcess_L2_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t,MemLp (M t) 2 μ)
    (τ : ℕ → ι) (hτ : Monotone τ) (H : ℕ → Ω → ℝ) (N : ℕ)
    (hH : ∀ k<N,StronglyMeasurable[ℱ (τ k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k<N,∀ ω,|H k ω|≤C) (t : ι) :
    (∫ ω,(elementaryMartingaleProcess M τ H N t ω)^2 ∂μ)≤
      C^2*(∫ ω,(M (min t (τ N)) ω-M (min t (τ 0)) ω)^2 ∂μ) := by
  have he : elementaryMartingaleProcess M τ H N t=
      elementaryMartingaleIntegral (fun u => M (min u t)) τ H N := by
    funext ω
    simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,elementaryMartingaleIntegral,min_comm]
  rw [he]
  simpa only [min_comm] using elementaryMartingaleIntegral_L2_bound μ ℱ
    (fun u => M (min u t)) (martingale_deterministic_stop μ ℱ M hM t)
    (fun u => hM2 _) τ hτ H N hH C hC hb

end
end LSV
