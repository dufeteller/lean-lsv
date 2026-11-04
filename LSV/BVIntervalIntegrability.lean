import LSV.EntropyEntryBV

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Measurability on an interval follows from BV by a constant-endpoint
extension. It is not an extra hypothesis on the entropy representative. -/
theorem bv_interval_aestronglyMeasurable (H : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hH : BoundedVariationOn H (Icc a b)) :
    AEStronglyMeasurable H (volume.restrict (Icc a b)) := by
  let φ := fun t : ℝ => max a (min t b)
  have hφ : Monotone φ := monotone_const.max (monotone_id.min monotone_const)
  have hm : MapsTo φ univ (Icc a b) := by
    intro t _
    exact ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hg : BoundedVariationOn (H ∘ φ) univ :=
    ne_top_of_le_ne_top hH (eVariationOn.comp_le_of_monotoneOn H φ (hφ.monotoneOn _) hm)
  apply hg.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Function.comp_apply,φ,min_eq_left ht.2,max_eq_right ht.1]

/-- The exponential coercivity term is interval integrable for BV H;
there is no independent exponential-moment assumption in the comparison. -/
theorem bv_interval_exp_integrable (H : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hH : BoundedVariationOn H (Icc a b)) :
    IntervalIntegrable (fun t => Real.exp (2*H t)) volume a b := by
  have hm := bv_interval_aestronglyMeasurable H a b hab hH
  have hmeas : AEStronglyMeasurable (fun t => Real.exp (2*H t)) (volume.restrict (Icc a b)) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hm.const_mul 2)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply Integrable.of_bound hmeas (Real.exp (2*(H a+(eVariationOn H (Icc a b)).toReal)))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hb := hH.sub_le ht (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  linarith
end
end LSV
