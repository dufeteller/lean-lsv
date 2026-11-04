import LSV.DiscreteTimeIntegrationByParts

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integration of a continuous test against the actual zero-extended cell
interpolant, with all integrability obligations proved on the finite cells. -/
theorem finiteCellStep_weighted_integral {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (G : Fin N → ℝ) (β : ℝ → ℝ) (hβ : Continuous β) :
    Integrable (fun t => β t * finiteCellStep τ G t) ∧
    (∫ t, β t * finiteCellStep τ G t) =
      ∑ i : Fin N, (∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t) * G i := by
  have hi (i : Fin N) : Integrable
      ((gridTimeCell τ i).indicator (fun t => β t * G i)) volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact ((hβ.mul_const (G i)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he : (fun t => β t * finiteCellStep τ G t) =
      fun t => ∑ i : Fin N, (gridTimeCell τ i).indicator (fun t => β t * G i) t := by
    funext t
    simp only [finiteCellStep, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t ∈ gridTimeCell τ i <;> simp [ht]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (show MeasurableSet (gridTimeCell τ i) from measurableSet_Ioc),
    integral_mul_const]
  rw [show gridTimeCell τ i = Ioc ((i.val:ℝ)*τ) (((i.val:ℝ)+1)*τ) from rfl,
    ← intervalIntegral.integral_of_le (by nlinarith : (i.val:ℝ)*τ ≤ ((i.val:ℝ)+1)*τ)]

/-- Left endpoint quadrature error. The Lipschitz constant concerns the
TEST only; no temporal regularity of the density or finite flux is assumed. -/
theorem finiteCellStep_left_quadrature_bound {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (G : Fin N → ℝ) (C : ℝ) (hG : ∀ i, |G i| ≤ C)
    (β : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) :
    |(∫ t, β t * finiteCellStep τ G t) -
      ∑ i : Fin N, τ * β ((i.val:ℝ)*τ) * G i| ≤
      (N:ℝ) * τ * (K:ℝ) * τ * C := by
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
    _ ≤ ∑ _i : Fin N, (K:ℝ)*τ*τ*C := by
      apply Finset.sum_le_sum
      intro i _
      have he : (∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t)*G i -
          τ*β ((i.val:ℝ)*τ)*G i =
          ((∫ t in (i.val:ℝ)*τ..((i.val:ℝ)+1)*τ, β t)-τ*β ((i.val:ℝ)*τ))*G i := by ring
      rw [he, abs_mul]
      exact mul_le_mul (hi i) (hG i) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end
end LSV
