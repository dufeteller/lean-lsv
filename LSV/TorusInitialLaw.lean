import LSV.ContinuousDensityProbability

open MeasureTheory Set Filter
open scoped Topology CompactlySupported
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarCurve

/-- The original initial density with unnormalised rectangle Lebesgue measure. -/
def initialRectangleMeasure (g : SmoothPeriodicScalarCurve) : Measure (ℝ × ℝ) :=
  (rectangleMeasure g.initial.Lx g.initial.Ly).withDensity
    (fun z => ENNReal.ofReal (g.initial.p z))

instance initialRectangle_probability (g : SmoothPeriodicScalarCurve) :
    IsProbabilityMeasure g.initialRectangleMeasure := by
  apply withDensity_probability _ _
    (continuous_rect_integrable g.initial.Lx g.initial.Ly (fun x y => g.initial.p (x,y)) g.initial.sp.continuous)
    (ae_of_all _ (fun z => (g.initial.pp z).le))
  exact (rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly g.initial.p g.initial.sp.continuous).symm.trans g.initial_mass

/-- Pushforward only identifies coordinates modulo their original periods. -/
def initialTorusLaw (g : SmoothPeriodicScalarCurve) : ProbabilityMeasure (UnitAddTorus (Fin 2)) :=
  ProbabilityMeasure.map (⟨g.initialRectangleMeasure,g.initialRectangle_probability⟩ : ProbabilityMeasure (ℝ × ℝ))
    (normalizedTorusPoint g.initial.Lx g.initial.Ly)

theorem initialTorusLaw_integral (g : SmoothPeriodicScalarCurve) (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (∫ z, f z ∂(g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=
      densityTestPairing g.initial.Lx g.initial.Ly g.initial.p
        (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) := by
  change (∫ z, f z ∂Measure.map (normalizedTorusPoint g.initial.Lx g.initial.Ly) g.initialRectangleMeasure)=_
  rw [integral_map_of_stronglyMeasurable
    (normalizedTorusPoint_continuous _ _).measurable f.continuous.stronglyMeasurable]
  rw [initialRectangleMeasure,integral_withDensity_ofReal _ _ g.initial.sp.continuous.measurable.aemeasurable
    (ae_of_all _ (fun z => (g.initial.pp z).le))]
  exact (rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly _
    (g.initial.sp.continuous.mul (f.continuous.comp (normalizedTorusPoint_continuous _ _)))).symm
end SmoothPeriodicScalarCurve

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Exact initial law as an equality of probability measures, not just an
occupation-a.e. assertion or a trace assumed in the data. -/
theorem torusLawReal_initial_eq (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    S.torusLawReal hg L 0=g.initialTorusLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact (S.torusLawReal_initial_moments hg L f.toContinuousMap).trans
    (g.initialTorusLaw_integral f.toContinuousMap).symm
end SelectedFiniteDensitySequence
end
end LSV
