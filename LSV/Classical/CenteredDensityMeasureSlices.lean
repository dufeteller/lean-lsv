import LSV.MeasureAEEqCountable
import LSV.Classical.CenteredDensityTimewise

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- One exceptional set handles all spatial Borel sets: the actual centred
law has exactly the zero-extension density at almost every time. -/
theorem centeredLaw_density_measure_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      (S.centeredLaw hg L t : Measure (ℝ×ℝ))=
        volume.withDensity (fun z=>ENNReal.ofReal (S.centeredDensity L (t,z))) := by
  apply measures_ae_eq_of_setwise_ae
  intro A hA
  filter_upwards [S.centeredLaw_set_mass_timewise hg L A hA] with t ht
  rw [withDensity_apply _ hA]
  exact ht

end ClassicalSelectedFiniteDensitySequence
end
end LSV
