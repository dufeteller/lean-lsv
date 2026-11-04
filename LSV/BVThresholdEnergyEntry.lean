import LSV.BVEnergyCorrections

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Book comparison, including its threshold, from the integrated BV energy
inequality. Sources and dissipation are only L1; singular losses are allowed. -/
theorem entropy_entry_threshold_from_energy_BV (H A f : ℝ → ℝ)
    (a b c Q threshold : ℝ) (hab : a < b) (hc : 0 < c) (hQ : 0 < Q)
    (hH : BoundedVariationOn H (uIcc a b))
    (hA : IntervalIntegrable A volume a b) (hf : IntervalIntegrable f volume a b)
    (hA0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ A t)
    (hf0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ f t)
    (henergy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x)
    (hcoercive : ∀ᵐ t, t ∈ Icc a b → threshold ≤ H t → Real.exp (2*H t) ≤ Q*A t) :
    H b ≤ (∫ t in a..b, f t)+max threshold (-1/2*Real.log (2*(c/Q)*(b-a))) := by
  have hm := bv_energy_corrected_antitone_of_increments H A f a b c hab.le hc.le hf hA0 henergy
  have hfull := bv_energy_full_correction_antitone H A f a b c hab.le hf hA henergy
  have hd := bv_energy_derivative_bound_from_correction H A f a b c hab hH hf hA hfull
  apply entropy_entry_threshold_BV_of_corrected_antitone H f a b (c/Q) threshold
    hab (div_pos hc hQ) hH hm hf hf0
  filter_upwards [hd,hcoercive] with t hdt hct
  intro ht hHt
  have hb := mul_le_mul_of_nonneg_left (hct ht hHt) (div_nonneg hc.le hQ.le)
  have heq : (c/Q)*(Q*A t)=c*A t := by field_simp
  rw [heq] at hb
  linarith [hdt ht]
end
end LSV
