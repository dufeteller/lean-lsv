import LSV.ActualGridEntropyTests
open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
/-- Test quadrature is controlled by total L1 mass, never a pointwise bound
on the dissipation. This is the budget available in the book. -/
theorem finiteCellStep_left_quadrature_mass_bound {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (G : Fin N → ℝ)
    (β : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) :
    |(∫ t, β t * finiteCellStep τ G t) -
      ∑ i : Fin N, τ * β ((i.val:ℝ)*τ) * G i| ≤
      (K:ℝ)*τ*(∑ i : Fin N, τ*|G i|) := by
  rw [(finiteCellStep_weighted_integral τ hτ G β hβ.continuous).2,
    ← Finset.sum_sub_distrib]
  have hi (i : Fin N) :
      |(∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t) - τ*β ((i.val:ℝ)*τ)| ≤
      (K:ℝ)*τ*τ := by
    have hab : (i.val:ℝ)*τ ≤ ((i.val:ℝ)+1)*τ := by nlinarith
    have hlength : ((i.val:ℝ)+1)*τ - (i.val:ℝ)*τ = τ := by ring
    have hdiff : (∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ,
        β t - β ((i.val:ℝ)*τ)) =
        (∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t) - τ*β ((i.val:ℝ)*τ) := by
      rw [intervalIntegral.integral_sub (hβ.continuous.intervalIntegrable _ _)
        (intervalIntegrable_const), intervalIntegral.integral_const]
      simp only [smul_eq_mul, hlength]
    rw [← hdiff]
    have hb : ∀ t ∈ uIoc ((i.val:ℝ)*τ) (((i.val:ℝ)+1)*τ),
        ‖β t-β ((i.val:ℝ)*τ)‖ ≤ (K:ℝ)*τ := by
      intro t ht
      rw [uIoc_of_le hab] at ht
      have hh := hβ.dist_le_mul t ((i.val:ℝ)*τ)
      simp only [Real.dist_eq] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hh
      have hx : t-(i.val:ℝ)*τ ≤ τ := by linarith [ht.2]
      have hm := mul_le_mul_of_nonneg_left hx K.coe_nonneg
      simpa only [Real.norm_eq_abs] using hh.trans hm
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [Real.norm_eq_abs, hlength, abs_of_nonneg hτ] using hh
  calc
    _ ≤ ∑ i : Fin N, |(∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t)*G i -
        τ*β ((i.val:ℝ)*τ)*G i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, (K:ℝ)*τ*τ*|G i| := by
      apply Finset.sum_le_sum
      intro i _
      have he : (∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t)*G i -
          τ*β ((i.val:ℝ)*τ)*G i =
          ((∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t)-τ*β ((i.val:ℝ)*τ))*G i := by ring
      rw [he, abs_mul]
      exact mul_le_mul_of_nonneg_right (hi i) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
end
end LSV
