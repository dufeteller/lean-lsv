import LSV.TorusFactorMarginal
import LSV.Classical.PeriodicCalibratedGeneratorExistence

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def torusFactorLaw (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) (t : ℝ) : ProbabilityMeasure UnitAddCircle :=
  ProbabilityMeasure.map (S.torusLawReal hg L t) (fun z : UnitAddTorus (Fin 2) => z 1)

theorem torusFactorLaw_continuous (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Continuous (S.torusFactorLaw hg L) :=
  (ProbabilityMeasure.continuous_map (continuous_apply 1)).comp (S.torusLawReal_continuous hg L)

theorem torusFactorLaw_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (h : UnitAddCircle → ℝ) (hh : Measurable h) :
    (∫ z, h z ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))=
      ∫ z, h (z 1) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) :=
  integral_map_of_stronglyMeasurable
    (show Measurable (fun z : UnitAddTorus (Fin 2) => z 1) from (continuous_apply 1).measurable)
    hh.stronglyMeasurable

theorem torusFactorLaw_initial (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    S.torusFactorLaw hg L 0=ProbabilityMeasure.map g.initialTorusLaw (fun z : UnitAddTorus (Fin 2) => z 1) := by
  unfold torusFactorLaw
  rw [S.torusLawReal_initial_eq hg L]

/-- All nonnegative scalar moments are the moments of the actual factor
marginal, without an integrability convention or an independent scalar law. -/
theorem torusFactorLaw_lintegral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (h : UnitAddCircle → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ z, h z ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))=
      ∫⁻ z, h (z 1) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) :=
  lintegral_map' hh.aemeasurable (show Measurable (fun z : UnitAddTorus (Fin 2) => z 1) from (continuous_apply 1).measurable).aemeasurable
end ClassicalSelectedFiniteDensitySequence
end
end LSV
