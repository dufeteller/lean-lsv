import LSV.ActualLimitSourceFields
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualCovarianceMeanLimit
import LSV.Classical.MixedFluxModelIdentity

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem limitSourceMoment_variance (L : S.StrongDensityLimit) (tx : ℝ × ℝ) :
    S.limitSourceMoment L g.timeV tx=g.limitConditionalMoment L.density tx := rfl

/-- The limiting K uses the exact conditional law determined by the SAME
limit p, not an independently postulated field. -/
theorem limitEntropyKField_actual_conditional_law (L : S.StrongDensityLimit) (tx : ℝ × ℝ) :
    S.limitEntropyKField L tx = g.limitConditionalMoment L.density tx *
      Calibration.conditionalMoment (ν:=volume.restrict (Icc 0 g.initial.Ly))
        (g.limitAssociatedDensity L.density) (fun w => (g.limitAssociatedVariance w)⁻¹) g.q tx-1 := rfl

/-- Exact identification of the limiting covariance mean with the actual
calibrated flux of the SAME density. No derivative of M, nonzero density,
or extra integrability premise is used for this fiber algebra. -/
theorem limitCovarianceMeanField_actual_flux (L : S.StrongDensityLimit) (tx : ℝ × ℝ) :
    S.limitCovarianceMeanField L tx =
      (∫ y in Icc 0 g.initial.Ly,
        g.limitCalibratedFlux L.density (tx,y)*g.timeLogX (tx.1,(tx.2,y)))/g.q tx := by
  have he : (fun y => g.limitCalibratedFlux L.density (tx,y)*g.timeLogX (tx.1,(tx.2,y))) =
      (fun y => (g.timeV (tx.1,(tx.2,y))*g.timeLogX (tx.1,(tx.2,y)))*
        L.density (tx.1,(tx.2,y))/g.limitConditionalMoment L.density tx) := by
    funext y
    change (g.timeV (tx.1,(tx.2,y))*L.density (tx.1,(tx.2,y))/
      g.limitConditionalMoment L.density tx)*g.timeLogX (tx.1,(tx.2,y))=_
    ring
  rw [he,integral_div]
  unfold limitCovarianceMeanField limitSourceMoment
  change ((_ / g.q tx) / g.limitConditionalMoment L.density tx) = _
  ring
end ClassicalSelectedFiniteDensitySequence

end
end LSV
