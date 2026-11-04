import LSV.RealTimeTorusLaw
import LSV.Classical.ConstructedTorusProbabilityCurve

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
open scoped CompactlySupported
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def torusLawReal (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) : ProbabilityMeasure (UnitAddTorus (Fin 2)) :=
  S.torusLaw hg L ⟨closedTimeClamp g.T t,closedTimeClamp_mem g.T t g.positive_T.le⟩

theorem torusLawReal_continuous (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Continuous (S.torusLawReal hg L) :=
  (S.torusLaw_continuous hg L).comp
    ((closedTimeClamp_continuous g.T).subtype_mk (fun t => closedTimeClamp_mem g.T t g.positive_T.le))

theorem torusLawReal_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (∫ z, f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))=S.torusMoment hg L f t := by
  have h := S.torusLaw_integral hg L
    ⟨closedTimeClamp g.T t,closedTimeClamp_mem g.T t g.positive_T.le⟩ f
  exact h.trans (congrArg (S.torusMoment hg L f) (closedTimeClamp_eq g.T t ht))

/-- Each continuous test of the narrowly continuous law curve is identified
with the spatial moment of the SAME occupation density. -/
theorem torusLawReal_occupation_moments (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (fun t => ∫ z, f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) =ᵐ[compactTimeMeasure g.T]
      (fun t => ∫ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)*L.density (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) := by
  have hm := (S.continuousMoment_spec hg L _
    (f.continuous.comp (normalizedTorusPoint_continuous _ _))
    (normalized_torus_test_periodic _ _ g.initial.hLx g.initial.hLy f)).2.2.1
  filter_upwards [hm,ae_restrict_mem measurableSet_Icc] with t h ht
  rw [S.torusLawReal_integral hg L t ht f]
  exact h

theorem torusLawReal_initial_moments (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (∫ z, f z ∂(S.torusLawReal hg L 0 : Measure (UnitAddTorus (Fin 2))))=
      densityTestPairing g.initial.Lx g.initial.Ly g.initial.p
        (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) := by
  rw [S.torusLawReal_integral hg L 0 ⟨le_rfl,g.positive_T.le⟩ f]
  exact (S.continuousMoment_spec hg L _
    (f.continuous.comp (normalizedTorusPoint_continuous _ _))
    (normalized_torus_test_periodic _ _ g.initial.hLx g.initial.hLy f)).2.2.2
end ClassicalSelectedFiniteDensitySequence
end
end LSV
