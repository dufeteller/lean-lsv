import LSV.BVEntropyEnergyEntry

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Threshold comparison for BV entropy. If the corrected entropy crosses
below the threshold, antitonicity keeps it there. Otherwise the full
exponential comparison applies, including its singular/jump increments. -/
theorem entropy_entry_threshold_BV_of_corrected_antitone
    (H f : ℝ → ℝ) (a b c threshold : ℝ) (hab : a < b) (hc : 0 < c)
    (hH : BoundedVariationOn H (uIcc a b))
    (hmono : AntitoneOn (fun t => H t-(∫ s in a..t, f s)) (Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hf0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ f t)
    (hineq : ∀ᵐ t, t ∈ Icc a b → threshold ≤ H t →
      deriv H t+c*Real.exp (2*H t) ≤ f t) :
    H b ≤ (∫ t in a..b, f t)+max threshold (-1/2*Real.log (2*c*(b-a))) := by
  let F := fun t => ∫ s in a..t, f s
  by_cases hb : H b-F b ≤ threshold
  · have hm := le_max_left threshold (-1/2*Real.log (2*c*(b-a)))
    change H b ≤ F b+max threshold (-1/2*Real.log (2*c*(b-a)))
    linarith
  · have habove : ∀ t ∈ Icc a b, threshold ≤ H t := by
      intro t ht
      have hm := hmono ht (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩) ht.2
      have hF0 : 0 ≤ F t := by
        apply intervalIntegral.integral_nonneg_of_ae_restrict ht.1
        apply (ae_restrict_iff' measurableSet_Icc).mpr
        filter_upwards [hf0] with x hx
        intro hxt
        exact hx ⟨hxt.1,hxt.2.trans ht.2⟩
      change H b-F b ≤ H t-F t at hm
      linarith
    have hfull : ∀ᵐ t, t ∈ Icc a b → deriv H t+c*Real.exp (2*H t) ≤ f t :=
      hineq.mono (fun t ht htab => ht htab (habove t htab))
    have he := entropy_entry_BV_of_corrected_antitone H f a b c hab hc hH hmono hf hf0 hfull
    have hm := le_max_right threshold (-1/2*Real.log (2*c*(b-a)))
    linarith
end
end LSV
