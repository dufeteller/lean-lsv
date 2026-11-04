import LSV.BVEntropyMeasureInequality

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- BV entropy entry from the book's integrated energy inequality and
coercivity, at unchanged coefficients c/Q and with only L1 forcing.
No continuity/AC assumption on H and no starting entropy bound. -/
theorem entropy_entry_from_energy_BV (H A f : ℝ → ℝ) (a b c Q : ℝ)
    (hab : a < b) (hc : 0 < c) (hQ : 0 < Q)
    (hH : BoundedVariationOn H (uIcc a b))
    (hA : IntervalIntegrable A volume a b) (hf : IntervalIntegrable f volume a b)
    (hf0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ f t)
    (henergy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x)
    (hcoercive : ∀ᵐ t, t ∈ Icc a b → Real.exp (2*H t) ≤ Q*A t) :
    H b ≤ (∫ t in a..b, f t)-1/2*Real.log (2*(c/Q)*(b-a)) := by
  have hHcc : BoundedVariationOn H (Icc a b) := by simpa [uIcc_of_le hab.le] using hH
  have he := bv_interval_exp_integrable H a b hab.le hHcc
  apply entropy_entry_boundedVariation H f a b (c/Q) hab (div_pos hc hQ) hH hf hf0
  intro s hs t ht hst
  have hsu : s ∈ uIcc a b := by simpa [uIcc_of_le hab.le] using hs
  have htu : t ∈ uIcc a b := by simpa [uIcc_of_le hab.le] using ht
  have hAst := hA.mono_set (uIcc_subset_uIcc hsu htu)
  have hest := he.mono_set (uIcc_subset_uIcc hsu htu)
  have hcov : (fun x => Real.exp (2*H x)) ≤ᵐ[volume.restrict (Icc s t)] (fun x => Q*A x) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hcoercive] with x hx
    intro hxt
    exact hx ⟨hs.1.trans hxt.1,hxt.2.trans ht.2⟩
  have hi := intervalIntegral.integral_mono_ae_restrict hst hest (hAst.const_mul Q) hcov
  rw [intervalIntegral.integral_const_mul] at hi
  have hh := mul_le_mul_of_nonneg_left hi (div_nonneg hc.le hQ.le)
  have heq : (c/Q)*(Q*(∫ x in s..t, A x))=c*(∫ x in s..t, A x) := by field_simp
  rw [heq] at hh
  linarith [henergy s hs t ht hst]
end
end LSV
