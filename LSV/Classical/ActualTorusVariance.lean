import LSV.ActualTorusVariance
import LSV.Classical.BorelConditionalCoefficients

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem actual_price_flux_completed_variance (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    (g.limitPriceFlux L.density) =ᵐ[activeJointMeasure g.T g.initial.Lx g.initial.Ly]
      (fun w => S.rectangularEffectiveVariance L (w.1.1,(w.1.2,w.2))*L.density (w.1.1,(w.1.2,w.2))) := by
  have hm : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      S.positiveConditionalMoment L w.1=g.limitConditionalMoment L.density w.1 :=
    Measure.quasiMeasurePreserving_fst.ae (S.positiveConditionalMoment_eq_ae hg L)
  filter_upwards [hm] with w hw
  change g.a w.1*(g.limitAssociatedVariance w*g.limitAssociatedDensity L.density w/g.limitConditionalMoment L.density w.1)=
    (g.a w.1*g.limitAssociatedVariance w/S.positiveConditionalMoment L w.1)*g.limitAssociatedDensity L.density w
  rw [hw]
  ring

/-- Integrability of the effective variance against the SAME density is
DERIVED from the calibrated price flux, not added as a coefficient premise. -/
theorem rectangularEffectiveVariance_weighted_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (fun w => L.density w*S.rectangularEffectiveVariance L w) S.occupationBase := by
  have hi := (S.remaining_generator_flux_L1_limits hg L).1.1.congr
    (S.actual_price_flux_completed_variance hg L)
  have hm := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hh : Integrable (fun w => S.rectangularEffectiveVariance L w*L.density w)
      ((activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi
  have he : activeTimeMeasure g.T=compactTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  rw [he] at hh
  simpa only [occupationBase,mul_comm] using hh

def torusEffectiveVariance (L : S.StrongDensityLimit) : ℝ × UnitAddTorus (Fin 2) → ℝ :=
  quotientBorelField g.initial.Lx g.initial.Ly (S.rectangularEffectiveVariance L)

theorem torusEffectiveVariance_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Measurable (S.torusEffectiveVariance L) :=
  quotientBorelField_measurable _ _ _ (S.rectangularEffectiveVariance_measurable hg L)

theorem torusEffectiveVariance_positive (L : S.StrongDensityLimit) (w : ℝ × UnitAddTorus (Fin 2)) :
    0 < S.torusEffectiveVariance L w :=
  S.rectangularEffectiveVariance_positive L _

theorem torusEffectiveVariance_law_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.torusEffectiveVariance L) (S.lawOccupation hg L) :=
  (S.quotientField_integrable_iff hg L _ (S.rectangularEffectiveVariance_measurable hg L)).mpr
    (S.rectangularEffectiveVariance_weighted_integrable hg L)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
