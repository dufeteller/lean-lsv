import LSV.BVEntropyThreshold

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- General dissipation version: the interval measure inequality controls
the singular part through a decreasing correction, without AC regularity. -/
theorem bv_energy_corrected_antitone_of_increments (H A f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hc : 0 ≤ c) (hf : IntervalIntegrable f volume a b)
    (hA0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ A t)
    (hen : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x) :
    AntitoneOn (fun t => H t-(∫ x in a..t, f x)) (Icc a b) := by
  intro s hs t ht hst
  have hsu : s ∈ uIcc a b := by simpa [uIcc_of_le hab] using hs
  have htu : t ∈ uIcc a b := by simpa [uIcc_of_le hab] using ht
  have he := intervalIntegral.integral_interval_sub_left
    (hf.mono_set (uIcc_subset_uIcc_left htu)) (hf.mono_set (uIcc_subset_uIcc_left hsu))
  have hp : 0 ≤ ∫ x in s..t, A x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hA0] with x hx
    intro hxt
    exact hx ⟨hs.1.trans hxt.1,hxt.2.trans ht.2⟩
  have hh := hen s hs t ht hst
  linarith [mul_nonneg hc hp]

/-- The integrated inequality is exactly antitonicity of the entropy plus
the primitive dissipation-minus-forcing correction. -/
theorem bv_energy_full_correction_antitone (H A f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (he : IntervalIntegrable A volume a b)
    (hen : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x) :
    AntitoneOn (fun t => H t+(∫ x in a..t, c*A x-f x)) (Icc a b) := by
  intro s hs t ht hst
  have hsu : s ∈ uIcc a b := by simpa [uIcc_of_le hab] using hs
  have htu : t ∈ uIcc a b := by simpa [uIcc_of_le hab] using ht
  have hi := (he.const_mul c).sub hf
  have hdiff := intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc_left htu)) (hi.mono_set (uIcc_subset_uIcc_left hsu))
  have hes := he.mono_set (uIcc_subset_uIcc hsu htu)
  have hfs := hf.mono_set (uIcc_subset_uIcc hsu htu)
  rw [intervalIntegral.integral_sub (hes.const_mul c) hfs,
    intervalIntegral.integral_const_mul] at hdiff
  have hh := hen s hs t ht hst
  linarith

/-- Differentiating the monotone correction a.e. recovers the density part
of the measure inequality. No differentiability or continuity of f is assumed. -/
theorem bv_energy_derivative_bound_from_correction (H A f : ℝ → ℝ) (a b c : ℝ)
    (hab : a < b) (hH : BoundedVariationOn H (uIcc a b))
    (hf : IntervalIntegrable f volume a b)
    (he : IntervalIntegrable A volume a b)
    (hm : AntitoneOn (fun t => H t+(∫ x in a..t, c*A x-f x)) (Icc a b)) :
    ∀ᵐ t, t ∈ Icc a b → deriv H t+c*A t ≤ f t := by
  have ha : a ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨le_rfl,hab.le⟩
  have hi := (he.const_mul c).sub hf
  have hna : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
  have hnb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
  filter_upwards [hH.ae_differentiableAt_of_mem_uIcc,hi.ae_hasDerivAt_integral,hna,hnb]
    with t hdt hpt hta htb
  intro ht
  have htu : t ∈ uIcc a b := by simpa [uIcc_of_le hab.le] using ht
  have hti : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),lt_of_le_of_ne ht.2 htb⟩
  have hd := (hdt htu).hasDerivAt.add (hpt htu a ha)
  have hn := hm.derivWithin_nonpos (x := t)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hti.1 hti.2)] at hn
  change HasDerivAt (fun t => H t+(∫ x in a..t, c*A x-f x))
    (deriv H t+(c*A t-f t)) t at hd
  rw [hd.deriv] at hn
  linarith


/-- Exact equivalence: the integrated energy inequality is not an extra
coercivity or regularity assumption over its monotone measure correction. -/
theorem bv_energy_increments_iff_correction_antitone (H A f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (he : IntervalIntegrable A volume a b)
 :
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x) ↔
    AntitoneOn (fun t => H t+(∫ x in a..t, c*A x-f x)) (Icc a b) := by
  constructor
  · exact bv_energy_full_correction_antitone H A f a b c hab hf he
  · intro hm s hs t ht hst
    have hsu : s ∈ uIcc a b := by simpa [uIcc_of_le hab] using hs
    have htu : t ∈ uIcc a b := by simpa [uIcc_of_le hab] using ht
    have hi := (he.const_mul c).sub hf
    have hdiff := intervalIntegral.integral_interval_sub_left
      (hi.mono_set (uIcc_subset_uIcc_left htu)) (hi.mono_set (uIcc_subset_uIcc_left hsu))
    have hes := he.mono_set (uIcc_subset_uIcc hsu htu)
    have hfs := hf.mono_set (uIcc_subset_uIcc hsu htu)
    rw [intervalIntegral.integral_sub (hes.const_mul c) hfs,
      intervalIntegral.integral_const_mul] at hdiff
    have hh := hm hs ht hst
    linarith
end
end LSV
