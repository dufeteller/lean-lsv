import LSV.ActualTorusGenerator
import LSV.Classical.TorusCovarianceCoefficients

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def rectangularGenerator (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  S.rectangularEffectiveVariance L w*(partialX (partialX φ) w.2-partialX φ w.2)/2+
  S.rectangularMixedCovariance L w*partialY (partialX φ) w.2+
  g.timeFactorDiffusion w*partialY (partialY φ) w.2/2+g.timeFactorDrift w*partialY φ w.2

def torusGenerator (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) : ℝ × UnitAddTorus (Fin 2) → ℝ :=
  quotientBorelField g.initial.Lx g.initial.Ly (S.rectangularGenerator L φ)

theorem rectangularGenerator_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : Measurable (S.rectangularGenerator L φ) := by
  have hsnd : Measurable (fun w : ℝ × (ℝ × ℝ) => w.2) := measurable_snd
  have hx := (smooth_partialX φ hφ).continuous.measurable.comp hsnd
  have hxx := (smooth_partialX _ (smooth_partialX φ hφ)).continuous.measurable.comp hsnd
  have hy := (smooth_partialY φ hφ).continuous.measurable.comp hsnd
  have hyy := (smooth_partialY _ (smooth_partialY φ hφ)).continuous.measurable.comp hsnd
  have hxy := (smooth_partialY _ (smooth_partialX φ hφ)).continuous.measurable.comp hsnd
  exact ((((S.rectangularEffectiveVariance_measurable hg L).mul (hxx.sub hx)).div_const 2).add
    ((S.rectangularMixedCovariance_measurable hg L).mul hxy)).add
    (((timeFactorDiffusion_measurable hg).mul hyy).div_const 2) |>.add
    ((timeFactorDrift_measurable hg).mul hy)

theorem torusGenerator_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : Measurable (S.torusGenerator L φ) :=
  quotientBorelField_measurable _ _ _ (S.rectangularGenerator_measurable hg L φ hφ)

/-- The full generator density is precisely the four ACTUAL identified
fluxes, including the price drift sign and mixed derivative coefficient. -/
theorem actual_generator_completed_coefficients (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    g.limitGeneratorKernel L.density β φ =ᵐ[activeJointMeasure g.T g.initial.Lx g.initial.Ly]
      (fun w => (β w.1.1*S.rectangularGenerator L φ (w.1.1,(w.1.2,w.2)))*L.density (w.1.1,(w.1.2,w.2))) := by
  filter_upwards [S.actual_price_flux_completed_variance hg L,S.actual_mixed_flux_completed_covariance hg L] with w hp hm
  simp only [ClassicalPeriodicScalarCurve.limitGeneratorKernel,ClassicalPeriodicScalarCurve.limitGeneratorFluxes,
    generatorTestWeights,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
  rw [hp,hm]
  unfold rectangularGenerator ClassicalPeriodicScalarCurve.limitFactorDiffusionFlux
    ClassicalPeriodicScalarCurve.limitFactorDriftFlux ClassicalPeriodicScalarCurve.limitAssociatedDensity
  ring

theorem rectangularGenerator_weighted_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : ℝ → ℝ) (hβ : Continuous β) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Integrable (fun w => L.density w*(β w.1*S.rectangularGenerator L φ w)) S.occupationBase :=
  S.weighted_coefficient_integrable_of_actual_flux L _ _
    (S.actual_generator_pairing_tendsto hg L β hβ φ hφ).2.1
    (S.actual_generator_completed_coefficients hg L β φ)

theorem torusGenerator_weighted_law_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : ℝ → ℝ) (hβ : Continuous β) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Integrable (fun w : ℝ × UnitAddTorus (Fin 2) => β w.1*S.torusGenerator L φ w) (S.lawOccupation hg L) := by
  exact (S.quotientField_integrable_iff hg L (fun w => β w.1*S.rectangularGenerator L φ w)
    ((hβ.measurable.comp measurable_fst).mul (S.rectangularGenerator_measurable hg L φ hφ))).mpr
    (S.rectangularGenerator_weighted_integrable hg L β hβ φ hφ)

/-- Reassociation of the actual compact occupation base and active joint
measure, including the null temporal endpoint, for arbitrary real fields. -/
theorem occupationBase_integral_as_activeJoint (C : ℝ × (ℝ × ℝ) → ℝ) :
    (∫ w, C w ∂S.occupationBase)=
      ∫ w : (ℝ × ℝ) × ℝ, C (w.1.1,(w.1.2,w.2)) ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
  have hm := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have he : activeTimeMeasure g.T=compactTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  change (∫ w, C w ∂(compactTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly))=_
  rw [← he]
  exact (hm.integral_comp' C).symm
end ClassicalSelectedFiniteDensitySequence
end
end LSV
