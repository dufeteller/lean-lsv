import LSV.WeakLocalization

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Local integrability of a bounded-derivative scalar composition. The
constant f(0) is handled on each compact set, not integrated over R2. -/
theorem locally_integrable_scalar_composition
    (p : (ℝ × ℝ) → ℝ) (hp : LocallyIntegrable p volume)
    (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, |f' s| ≤ C) :
    LocallyIntegrable (fun z => f (p z)) volume := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun s => (hf s).continuousAt)
  apply locallyIntegrable_iff.mpr
  intro K hK
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hpi : Integrable p (volume.restrict K) := hp.integrableOn_isCompact hK
  apply ((hpi.abs.const_mul C).add (integrable_const |f 0|)).mono'
    (hfc.comp_aestronglyMeasurable hpi.aestronglyMeasurable)
  exact ae_of_all _ (fun z => by
    have hh := scalar_derivative_lipschitz f f' C hf hb (p z) 0
    simp only [sub_zero] at hh
    simp only [Real.norm_eq_abs,Pi.add_apply]
    have ht := abs_add_le (f (p z)-f 0) (f 0)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add hh le_rfl))

theorem locally_integrable_composition_gradient
    (p D : (ℝ × ℝ) → ℝ) (hp : LocallyIntegrable p volume) (hD : LocallyIntegrable D volume)
    (f' : ℝ → ℝ) (hfc : Continuous f') (C : ℝ) (hb : ∀ s, |f' s| ≤ C) :
    LocallyIntegrable (fun z => f' (p z)*D z) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact (hD.integrableOn_isCompact hK).bdd_mul
    (hfc.comp_aestronglyMeasurable (hp.integrableOn_isCompact hK).aestronglyMeasurable)
    (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hb (p z)))

set_option maxHeartbeats 1200000 in
/-- C1 composition for a genuinely LOCAL weak field. The original weak
identity is localized with a constructed cutoff; no global integrability
of a variance or conditional moment is added. -/
theorem local_weak_scalar_composition
    (p D : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) (hw : HasWeakDirectionalDerivative p D v)
    (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hfc : Continuous f')
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, |f' s| ≤ C) :
    HasWeakDirectionalDerivative (fun z => f (p z)) (fun z => f' (p z)*D z) v := by
  refine ⟨locally_integrable_scalar_composition p hw.1 f f' hf C hC hb,
    locally_integrable_composition_gradient p D hw.1 hw.2.1 f' hfc C hb,?_⟩
  intro φ
  obtain ⟨θ,-,hθ⟩ := exists_smooth_cutoff_for_compact (tsupport (φ : (ℝ × ℝ) → ℝ)) φ.property.2
  obtain ⟨hP,hG,hPG⟩ := weak_derivative_cutoff p D v hw θ
  have hh := weak_scalar_composition (fun z => θ z*p z)
    (fun z => θ z*D z+smoothTestDerivative v θ z*p z) hP hG v hPG.2.2 f f' hf hfc C hC hb φ
  have heL : (∫ z, (f' (θ z*p z)*(θ z*D z+smoothTestDerivative v θ z*p z))*φ z) =
      (∫ z, (f' (p z)*D z)*φ z) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      by_cases hz : z ∈ tsupport (φ : (ℝ × ℝ) → ℝ)
      · obtain ⟨h1,h0⟩ := cutoff_one_and_derivative_zero θ v z (hθ z hz)
        simp [h1,h0]
      · have h0 : φ z=0 := Function.notMem_support.mp (fun h => hz (subset_closure h))
        simp [h0])
  have heR : (∫ z, f (θ z*p z)*smoothTestDerivative v φ z) =
      (∫ z, f (p z)*smoothTestDerivative v φ z) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      by_cases hz : z ∈ tsupport (φ : (ℝ × ℝ) → ℝ)
      · obtain ⟨h1,-⟩ := cutoff_one_and_derivative_zero θ v z (hθ z hz)
        simp [h1]
      · have h0 : smoothTestDerivative v φ z=0 := by
          change fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v=0
          rw [fderiv_of_notMem_tsupport ℝ hz]; simp
        simp [h0])
  rw [heL,heR] at hh
  exact hh

/-- Testing locally integrable weak fields uses actual integrable products. -/
theorem local_test_integrable (p : (ℝ × ℝ) → ℝ) (hp : LocallyIntegrable p volume)
    (φ : smoothCompactTests) : Integrable (fun z => p z*φ z) volume := by
  simpa only [mul_comm] using locally_integrable_compact_mul p φ hp φ.property.1.continuous φ.property.2
end
end LSV
