import LSV.ActualConditionalPowerMoments
import LSV.Classical.PeriodicCalibratedGeneratorExistence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem continuous_weight_actual_density_integrable (L : S.StrongDensityLimit)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Integrable (fun w => F w*L.density w)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  obtain ⟨K,hK,hb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  exact (supported_cylinder_product_bound g.T g.initial.Lx g.initial.Ly K hK F hF hb
    L.density (L1.integrable_coeFn L.density) L.support).1

end ClassicalSelectedFiniteDensitySequence
end
end LSV
