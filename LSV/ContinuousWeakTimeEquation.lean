import LSV.GlobalDistributionBV

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A continuous function with nonpositive distributional derivative is
antitone on the open interval. The BV representative is identified with
the original continuous function, rather than substituted for it. -/
theorem continuous_distribution_antitone (E : ℝ → ℝ) (l r : ℝ) (hlr : l < r)
    (hE : ContinuousOn E (Ioo l r))
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∀ t, 0 ≤ φ t) → 0 ≤ ∫ t, E t * deriv (φ : ℝ → ℝ) t) :
    AntitoneOn E (Ioo l r) := by
  obtain ⟨H, he, _, hrH, hinc⟩ := distribution_entropy_global_BV E (fun _ => 0) l r hlr
    (fun u v hu _ hv => (hE.mono (by intro x hx; exact ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩)).integrableOn_compact isCompact_Icc)
    (fun _ _ _ _ _ => intervalIntegrable_const)
    (fun φ hs hp => by simpa using neg_nonpos.mpr (hw φ hs hp))
  have hid : ∀ x ∈ Ioo l r, E x = H x := by
    intro x hx
    let u := (l+x)/2
    let v := (x+r)/2
    have hu : l < u := by dsimp [u]; linarith [hx.1]
    have hv : v < r := by dsimp [v]; linarith [hx.2]
    have hux : u ≤ x := by dsimp [u]; linarith [hx.1]
    have hxv : x < v := by dsimp [v]; linarith [hx.2]
    exact right_continuous_representative_unique E H u v x ⟨hux, hxv⟩
      (ae_restrict_of_ae_restrict_of_subset
        (by intro y hy; exact ⟨hu.trans_le hy.1, hy.2.trans_lt hv⟩) he)
      (hE.continuousAt (isOpen_Ioo.mem_nhds hx)).continuousWithinAt (hrH x hx)
  intro s hs t ht hst
  have hh := hinc s hs t ht hst
  rw [← hid s hs, ← hid t ht] at hh
  simpa only [intervalIntegral.integral_zero, sub_nonpos] using hh

/-- An L1 distributional time derivative of a continuous moment yields
its integral identity at EVERY time, including both endpoints. No time
derivative of the coefficients and no differentiability of the moment
are added as assumptions. -/
theorem continuous_weak_time_integral (m g : ℝ → ℝ) (l r : ℝ) (hlr : l < r)
    (hm : ContinuousOn m (Icc l r)) (hg : IntervalIntegrable g volume l r)
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      -(∫ t, m t * deriv (φ : ℝ → ℝ) t) = ∫ t, g t * φ t) :
    ∀ t ∈ Icc l r, m t = m l + ∫ s in l..t, g s := by
  let P := fun t => ∫ s in l..t, g s
  have hP : ContinuousOn P (Icc l r) := by
    have h := hg.absolutelyContinuousOnInterval_intervalIntegral
      (show l ∈ uIcc l r by rw [uIcc_of_le hlr.le]; exact ⟨le_rfl, hlr.le⟩)
    simpa only [uIcc_of_le hlr.le] using h.continuousOn
  have hmI : IntegrableOn m (Icc l r) := hm.integrableOn_compact isCompact_Icc
  have hplus := entropy_primitive_correction_weak_tests m g l r hlr hg hmI
    (fun φ hs _ => (hw φ hs).le)
  have hminus := entropy_primitive_correction_weak_tests (fun t => -m t) (fun t => -g t)
    l r hlr hg.neg hmI.neg (by
      intro φ hs _
      simp only [neg_mul, integral_neg]
      linarith [hw φ hs])
  have hanti : AntitoneOn (fun t => m t - P t) (Ioo l r) :=
    continuous_distribution_antitone _ l r hlr ((hm.sub hP).mono Ioo_subset_Icc_self) hplus
  have hantiNeg : AntitoneOn (fun t => -(m t - P t)) (Ioo l r) := by
    apply continuous_distribution_antitone _ l r hlr (((hm.sub hP).neg).mono Ioo_subset_Icc_self)
    intro φ hs hp
    change 0 ≤ ∫ t, -(m t-P t) * deriv (φ : ℝ → ℝ) t
    have he : (fun t => -(m t-P t)) =
        (fun t => -m t-(∫ s in l..t, -g s)) := by
      funext t
      rw [intervalIntegral.integral_neg]
      dsimp [P]
      ring
    change 0 ≤ ∫ t, (fun s => -(m s-P s)) t * deriv (φ : ℝ → ℝ) t
    rw [he]
    exact hminus φ hs hp
  let c := (l+r)/2
  have hc : c ∈ Ioo l r := by dsimp [c]; constructor <;> linarith
  have he : EqOn (fun t => m t-P t) (fun _ => m c-P c) (Ioo l r) := by
    intro t ht
    rcases le_total t c with htc | hct
    · exact le_antisymm (neg_le_neg_iff.mp (hantiNeg ht hc htc)) (hanti ht hc htc)
    · exact le_antisymm (hanti hc ht hct) (neg_le_neg_iff.mp (hantiNeg hc ht hct))
  have heclosed : EqOn (fun t => m t-P t) (fun _ => m c-P c) (Icc l r) :=
    he.of_subset_closure (hm.sub hP) continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hlr.ne])
  intro t ht
  have h1 := heclosed ht
  have h0 := heclosed (show l ∈ Icc l r from ⟨le_rfl, hlr.le⟩)
  simp only [P, intervalIntegral.integral_same, sub_zero] at h0
  change m t = m l + P t
  linarith

end
end LSV
