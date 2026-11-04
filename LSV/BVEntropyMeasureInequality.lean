import LSV.BVIntervalIntegrability

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The integrated energy inequality makes the entropy corrected by the
forcing primitive antitone. This controls the singular part, not just H' a.e. -/
theorem entropy_corrected_antitone_of_increments (H f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hc : 0 ≤ c) (hf : IntervalIntegrable f volume a b)
    (hen : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, Real.exp (2*H x)) ≤ ∫ x in s..t, f x) :
    AntitoneOn (fun t => H t-(∫ x in a..t, f x)) (Icc a b) := by
  intro s hs t ht hst
  have hsu : s ∈ uIcc a b := by simpa [uIcc_of_le hab] using hs
  have htu : t ∈ uIcc a b := by simpa [uIcc_of_le hab] using ht
  have he := intervalIntegral.integral_interval_sub_left
    (hf.mono_set (uIcc_subset_uIcc_left htu)) (hf.mono_set (uIcc_subset_uIcc_left hsu))
  have hp : 0 ≤ ∫ x in s..t, Real.exp (2*H x) :=
    intervalIntegral.integral_nonneg_of_forall hst (fun _ => (Real.exp_pos _).le)
  have hh := hen s hs t ht hst
  linarith [mul_nonneg hc hp]

/-- The integrated inequality is exactly antitonicity of the entropy plus
the primitive dissipation-minus-forcing correction. -/
theorem entropy_full_correction_antitone (H f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (he : IntervalIntegrable (fun t => Real.exp (2*H t)) volume a b)
    (hen : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, Real.exp (2*H x)) ≤ ∫ x in s..t, f x) :
    AntitoneOn (fun t => H t+(∫ x in a..t, c*Real.exp (2*H x)-f x)) (Icc a b) := by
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
theorem entropy_derivative_bound_from_correction (H f : ℝ → ℝ) (a b c : ℝ)
    (hab : a < b) (hH : BoundedVariationOn H (uIcc a b))
    (hf : IntervalIntegrable f volume a b)
    (he : IntervalIntegrable (fun t => Real.exp (2*H t)) volume a b)
    (hm : AntitoneOn (fun t => H t+(∫ x in a..t, c*Real.exp (2*H x)-f x)) (Icc a b)) :
    ∀ᵐ t, t ∈ Icc a b → deriv H t+c*Real.exp (2*H t) ≤ f t := by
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
  change HasDerivAt (fun t => H t+(∫ x in a..t, c*Real.exp (2*H x)-f x))
    (deriv H t+(c*Real.exp (2*H t)-f t)) t at hd
  rw [hd.deriv] at hn
  linarith

/-- Entry for a BV entropy in the integrated/measure formulation. Singular
continuous dissipation and arbitrary downward jumps are retained. -/
theorem entropy_entry_boundedVariation (H f : ℝ → ℝ) (a b c : ℝ)
    (hab : a < b) (hc : 0 < c) (hH : BoundedVariationOn H (uIcc a b))
    (hf : IntervalIntegrable f volume a b) (hf0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ f t)
    (hen : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t-H s+c*(∫ x in s..t, Real.exp (2*H x)) ≤ ∫ x in s..t, f x) :
    H b ≤ (∫ t in a..b, f t)-1/2*Real.log (2*c*(b-a)) := by
  have hHcc : BoundedVariationOn H (Icc a b) := by simpa [uIcc_of_le hab.le] using hH
  have he := bv_interval_exp_integrable H a b hab.le hHcc
  have hm := entropy_full_correction_antitone H f a b c hab.le hf he hen
  exact entropy_entry_BV_of_corrected_antitone H f a b c hab hc hH
    (entropy_corrected_antitone_of_increments H f a b c hab.le hc.le hf hen)
    hf hf0 (entropy_derivative_bound_from_correction H f a b c hab hH hf he hm)
end
end LSV
