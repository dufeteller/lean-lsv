import LSV.PeriodicGaussianLawIdentity
import LSV.Classical.GeneralInitialGaussian

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem ClassicalPeriodicScalarCurve.initialTorusLaw_gaussian
    (g : ClassicalPeriodicScalarCurve) (ε : ℝ) (he : 0 < ε)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hp : g.initial.p=gaussianInitialDensity g.initial.Lx g.initial.Ly ε
      g.initial.hLx g.initial.hLy he μ₀) :
    (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2)))=
      gaussianMollifiedTorusLaw g.initial.Lx g.initial.Ly ε μ₀ := by
  change Measure.map (normalizedTorusPoint g.initial.Lx g.initial.Ly)
    ((rectangleMeasure g.initial.Lx g.initial.Ly).withDensity
      (fun z => ENNReal.ofReal (g.initial.p z)))=_
  rw [hp]
  exact gaussianInitialDensity_torusLaw _ _ _ g.initial.hLx g.initial.hLy he μ₀

end
end LSV
