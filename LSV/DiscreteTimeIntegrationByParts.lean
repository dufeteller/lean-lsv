import LSV.FiniteCellInterpolation

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false

namespace LSV
noncomputable section

/-- Telescoping over the actual successor grid, including the initial endpoint. -/
theorem finite_grid_telescope {N : ℕ} (E : Fin (N+1) → ℝ) :
    (∑ i : Fin N, (E i.succ - E i.castSucc)) = E (Fin.last N) - E 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => E i.castSucc)
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Discrete integration by parts for successor (implicit) density values.
The test value multiplying each jump is the LEFT endpoint value. -/
theorem finite_grid_summation_by_parts {N : ℕ} (E B : Fin (N+1) → ℝ) :
    (∑ i : Fin N, E i.succ * (B i.succ - B i.castSucc)) =
      B (Fin.last N) * E (Fin.last N) - B 0 * E 0 -
        ∑ i : Fin N, B i.castSucc * (E i.succ - E i.castSucc) := by
  have h := finite_grid_telescope (fun i => B i * E i)
  have ha : (∑ i : Fin N, E i.succ * (B i.succ - B i.castSucc)) +
      (∑ i : Fin N, B i.castSucc * (E i.succ - E i.castSucc)) =
      ∑ i : Fin N, (B i.succ * E i.succ - B i.castSucc * E i.castSucc) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h] at ha
  linarith

/-- FTC on a genuine half-open grid cell. No time derivative of a density is
assumed: only the scalar test function is differentiated. -/
theorem grid_cell_derivative_integral {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (i : Fin N) (β β' : ℝ → ℝ) (hβ' : Continuous β')
    (hderiv : ∀ t, HasDerivAt β (β' t) t) :
    (∫ t in gridTimeCell τ i, β' t) =
      β (((i.val:ℝ)+1)*τ) - β ((i.val:ℝ)*τ) := by
  have hab : (i.val:ℝ)*τ ≤ ((i.val:ℝ)+1)*τ := by nlinarith
  rw [show gridTimeCell τ i = Ioc ((i.val:ℝ)*τ) (((i.val:ℝ)+1)*τ) from rfl,
    ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hβ'.intervalIntegrable _ _)

/-- Exact temporal integration by parts for the zero-extended implicit
interpolant. The initial term is derived from telescoping, not postulated. -/
theorem finiteCellStep_time_integration_by_parts {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (E : Fin (N+1) → ℝ) (β β' : ℝ → ℝ) (hβ' : Continuous β')
    (hderiv : ∀ t, HasDerivAt β (β' t) t) :
    Integrable (fun t => β' t * finiteCellStep τ (fun i => E i.succ) t) ∧
    (∫ t, β' t * finiteCellStep τ (fun i => E i.succ) t) =
      β ((N:ℝ)*τ) * E (Fin.last N) - β 0 * E 0 -
        ∑ i : Fin N, β ((i.val:ℝ)*τ) * (E i.succ - E i.castSucc) := by
  have hi (i : Fin N) : Integrable
      ((gridTimeCell τ i).indicator (fun t => β' t * E i.succ)) volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact ((hβ'.mul_const (E i.succ)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he : (fun t => β' t * finiteCellStep τ (fun i => E i.succ) t) =
      fun t => ∑ i : Fin N, (gridTimeCell τ i).indicator
        (fun t => β' t * E i.succ) t := by
    funext t
    simp only [finiteCellStep, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t ∈ gridTimeCell τ i <;> simp [ht]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hc (i : Fin N) : (∫ t, (gridTimeCell τ i).indicator
      (fun t => β' t * E i.succ) t) =
      E i.succ * (β (((i.val:ℝ)+1)*τ) - β ((i.val:ℝ)*τ)) := by
    rw [integral_indicator (show MeasurableSet (gridTimeCell τ i) from measurableSet_Ioc), integral_mul_const,
      grid_cell_derivative_integral τ hτ i β β' hβ' hderiv]
    ring
  simp_rw [hc]
  have h := finite_grid_summation_by_parts E (fun i => β ((i.val:ℝ)*τ))
  simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc,
    Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul] using h

end
end LSV
