import LSV.MartingaleFourthMomentSum
import LSV.ElementaryIntegralRefinement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fourth moments of bounded predictable transforms, with a constant
independent of the partition. No fourth moment of the initial state is used. -/
theorem elementaryMartingaleIntegral_fourth_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t,MemLp (M t) 2 μ)
    (u : ι → ℝ) (hu : Monotone u) (K : ℝ) (hK : 0≤K)
    (h4 : ∀ s t, s≤t → Integrable (fun ω => (M t ω-M s ω)^4) μ)
    (h4b : ∀ s t, s≤t → (∫ ω,(M t ω-M s ω)^4 ∂μ)≤K*(u t-u s)^2)
    (τ : ℕ → ι) (hτ : Monotone τ) (H : ℕ → Ω → ℝ)
    (ha : ∀ k, StronglyMeasurable[ℱ (τ k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k ω, |H k ω|≤C) (N : ℕ) :
    Integrable (fun ω => (elementaryMartingaleIntegral M τ H N ω)^4) μ ∧
    (∫ ω,(elementaryMartingaleIntegral M τ H N ω)^4 ∂μ)≤
      (4*C^2*Real.sqrt K*(u (τ N)-u (τ 0)))^2 := by
  let X := fun k ω => H k ω*(M (τ (k+1)) ω-M (τ k) ω)
  let B := fun k => (C^2*Real.sqrt K*(u (τ (k+1))-u (τ k)))^2
  have hx (k : ℕ) : MemLp (X k) 2 μ := memLp_two_bounded_mul μ _ (H k)
    ((hM2 _).sub (hM2 _)) ((ha k).mono (ℱ.le _)).aestronglyMeasurable C (hb k)
  have hx4 (k : ℕ) : Integrable (fun ω => (X k ω)^4) μ := by
    have hi := (h4 _ _ (hτ (Nat.le_succ k))).bdd_mul
      (((ha k).mono (ℱ.le _)).aestronglyMeasurable.pow 4)
      (c:=C^4) (ae_of_all _ (fun ω => by
        change |(H k ω)^4|≤C^4
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb k ω) 4))
    simpa only [X,mul_pow,Pi.pow_apply] using hi
  have hxb (k : ℕ) : (∫ ω,(X k ω)^4 ∂μ)≤B k := by
    have he := integral_mono_ae (hx4 k) ((h4 _ _ (hτ (Nat.le_succ k))).const_mul (C^4))
      (ae_of_all _ (fun ω => by
        change (H k ω*(M (τ (k+1)) ω-M (τ k) ω))^4≤C^4*(M (τ (k+1)) ω-M (τ k) ω)^4
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact fourth_abs_bound _ _ (hb k ω)))
    rw [integral_const_mul] at he
    apply (he.trans (mul_le_mul_of_nonneg_left (h4b _ _ (hτ (Nat.le_succ k))) (by positivity))).trans_eq
    dsimp [B]
    simp only [mul_pow,Real.sq_sqrt hK]
    ring
  have hxa (k : ℕ) : StronglyMeasurable[ℱ (τ (k+1))] (X k) :=
    ((ha k).mono (ℱ.mono (hτ (Nat.le_succ k)))).mul
      ((hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ (Nat.le_succ k)))))
  have hzero (k : ℕ) : condExp (ℱ (τ k)) μ (X k)=ᵐ[μ] (fun _ => 0) :=
    martingale_bounded_increment_condExp μ ℱ M hM hM2 _ _ (hτ (Nat.le_succ k))
      (H k) (ha k) C (hb k)
  have hs := conditional_zero_partition_fourth_moment μ ℱ τ hτ X hxa
    (fun k => (hx k).integrable (by norm_num)) hx4 hzero B (fun _ => sq_nonneg _) hxb N
  have he : (∑ k∈Finset.range N,Real.sqrt (B k))=C^2*Real.sqrt K*(u (τ N)-u (τ 0)) := by
    have he (k : ℕ) : Real.sqrt (B k)=C^2*Real.sqrt K*(u (τ (k+1))-u (τ k)) := by
      apply Real.sqrt_sq
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hu (hτ (Nat.le_succ k))))
    simp_rw [he]
    rw [← Finset.mul_sum,Finset.sum_range_sub (fun k => u (τ k))]
  rw [he] at hs
  simpa only [elementaryMartingaleIntegral,X,mul_assoc] using hs

end
end LSV
