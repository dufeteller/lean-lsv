import LSV.TorusLawWeakEquation
import LSV.Classical.ActualTorusGenerator

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Integrability of the temporal test term is inherited from the SAME
actual density-test limit, rather than from a formal Bochner convention. -/
theorem torus_law_temporal_test_integrable (L : S.StrongDensityLimit)
    (hg : g.SmoothFactorTimeProfile) (γ : ℝ → ℝ) (hγ : Continuous γ)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (f : C(UnitAddTorus (Fin 2),ℝ))
    (hf : ∀ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=φ z) :
    Integrable (fun w : ℝ × UnitAddTorus (Fin 2) => γ w.1*f w.2) (S.lawOccupation hg L) := by
  have hi := (S.actual_density_test_pairing_tendsto L γ hγ φ hφ).2.1
  have hw := S.weighted_coefficient_integrable_of_actual_flux L (fun w => γ w.1*φ w.2) _ hi
    (ae_of_all _ (fun _ => rfl))
  have hm : Measurable (fun w : ℝ × UnitAddTorus (Fin 2) => γ w.1*f w.2) :=
    (hγ.measurable.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  apply (S.lawOccupation_integrable_iff hg L _ hm).mpr
  apply hw.congr
  exact ae_of_all _ (fun w => by
    change L.density w*(γ w.1*φ w.2)=L.density w*(γ w.1*f (normalizedTorusPoint g.initial.Lx g.initial.Ly w.2))
    rw [hf])

/-- Full weak equation against the CONSTRUCTED torus law occupation measure.
The spatial test descends continuously; generator jets are taken in original
physical coordinates, so no unaccounted torus rescaling is introduced. -/
theorem actual_torus_law_weak_equation (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hT : β g.T=0) :
    ∃ f : C(UnitAddTorus (Fin 2),ℝ),
      (∀ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=φ z) ∧
      Integrable (fun w : ℝ × UnitAddTorus (Fin 2) => β' w.1*f w.2) (S.lawOccupation hg L) ∧
      Integrable (fun w : ℝ × UnitAddTorus (Fin 2) => β w.1*S.torusGenerator L φ w) (S.lawOccupation hg L) ∧
      (∫ w, β' w.1*f w.2 ∂S.lawOccupation hg L)+
      (∫ w, β w.1*S.torusGenerator L φ w ∂S.lawOccupation hg L)+
      β 0*(∫ z, f z ∂(g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=0 := by
  obtain ⟨f,hf⟩ := periodic_test_descends g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy φ hφ.continuous hp
  refine ⟨f,hf,S.torus_law_temporal_test_integrable L hg β' hβ' φ hφ.continuous f hf,
    S.torusGenerator_weighted_law_integrable hg L β hβ.continuous φ hφ,?_⟩
  have htime : (∫ w, β' w.1*f w.2 ∂S.lawOccupation hg L)=
      ∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φ (w.1.2,w.2)*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
    have hm : Measurable (fun w : ℝ × UnitAddTorus (Fin 2) => β' w.1*f w.2) :=
      (hβ'.measurable.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
    rw [S.lawOccupation_integral_transfer hg L (fun w => β' w.1*f w.2) hm]
    rw [S.occupationBase_integral_as_activeJoint]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => by
      change L.density (w.1.1,(w.1.2,w.2))*(β' w.1.1*f (normalizedTorusPoint g.initial.Lx g.initial.Ly (w.1.2,w.2)))=_
      rw [hf]
      change L.density (w.1.1,(w.1.2,w.2))*(β' w.1.1*φ (w.1.2,w.2))=_
      unfold ClassicalPeriodicScalarCurve.limitAssociatedDensity
      ring)
  have hgen : (∫ w, β w.1*S.torusGenerator L φ w ∂S.lawOccupation hg L)=
      ∫ w, g.limitGeneratorKernel L.density β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
    have h := S.quotientField_integral_transfer hg L
      (fun w => β w.1*S.rectangularGenerator L φ w)
      ((hβ.continuous.measurable.comp measurable_fst).mul (S.rectangularGenerator_measurable hg L φ hφ))
    change (∫ w, β w.1*S.torusGenerator L φ w ∂S.lawOccupation hg L)=_ at h
    rw [h,S.occupationBase_integral_as_activeJoint]
    apply integral_congr_ae
    filter_upwards [S.actual_generator_completed_coefficients hg L β φ] with w hw
    rw [hw]
    ring
  have hini := g.initialTorusLaw_integral f
  have heφ : (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z))=φ := funext hf
  rw [heφ] at hini
  rw [htime,hgen,hini]
  exact S.actual_weak_identity_smooth_periodic hg L φ hφ hp β β' K hβ hβ' hd hT
/-- The same weak equation in its genuine iterated-law form. Both Fubini
steps use the integrability derived above. -/
theorem actual_torus_iterated_law_weak_equation (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hT : β g.T=0) :
    ∃ f : C(UnitAddTorus (Fin 2),ℝ),
      (∀ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=φ z) ∧
      (∫ t, ∫ z, β' t*f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)+
      (∫ t, ∫ z, β t*S.torusGenerator L φ (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)+
      β 0*(∫ z, f z ∂(g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=0 := by
  obtain ⟨f,hf,hi,hgen,heq⟩ := S.actual_torus_law_weak_equation hg L φ hφ hp β β' K hβ hβ' hd hT
  refine ⟨f,hf,?_⟩
  have ht := Measure.integral_compProd hi
  have hG := Measure.integral_compProd hgen
  change (∫ w, β' w.1*f w.2 ∂S.lawOccupation hg L)=
    (∫ t, ∫ z, β' t*f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T) at ht
  change (∫ w, β w.1*S.torusGenerator L φ w ∂S.lawOccupation hg L)=
    (∫ t, ∫ z, β t*S.torusGenerator L φ (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T) at hG
  rw [← ht,← hG]
  exact heq
end ClassicalSelectedFiniteDensitySequence
end
end LSV
