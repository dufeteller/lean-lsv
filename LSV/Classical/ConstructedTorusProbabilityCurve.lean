import LSV.ConstructedTorusProbabilityCurve
import LSV.Classical.TorusMomentFunctional

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
open scoped CompactlySupported
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem torusMoment_riesz_probability (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    IsProbabilityMeasure (RealRMK.rieszMeasure (S.torusMomentFunctional hg L t ht)) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := RealRMK.integral_rieszMeasure (S.torusMomentFunctional hg L t ht)
    (CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const (UnitAddTorus (Fin 2)) (1:ℝ)))
  rw [S.torusMomentFunctional_one hg L t ht] at h
  change (∫ _x, (1:ℝ) ∂RealRMK.rieszMeasure (S.torusMomentFunctional hg L t ht))=1 at h
  simpa only [integral_const,smul_eq_mul,mul_one] using h

/-- A genuine probability measure representing ALL constructed moments at
once. Its existence follows from kernel-checked Riesz representation. -/
def torusLaw (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : Icc (0:ℝ) g.T) : ProbabilityMeasure (UnitAddTorus (Fin 2)) :=
  ⟨RealRMK.rieszMeasure (S.torusMomentFunctional hg L t t.property),
    S.torusMoment_riesz_probability hg L t t.property⟩

theorem torusLaw_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : Icc (0:ℝ) g.T) (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (∫ z, f z ∂(S.torusLaw hg L t : Measure (UnitAddTorus (Fin 2))))=S.torusMoment hg L f t := by
  exact RealRMK.integral_rieszMeasure (S.torusMomentFunctional hg L t t.property)
    (CompactlySupportedContinuousMap.continuousMapEquiv f)

/-- Narrow continuity is PROVED from constructed continuous moments, not
postulated in the probability data. -/
theorem torusLaw_continuous (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Continuous (S.torusLaw hg L) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have he : (fun t : Icc (0:ℝ) g.T => ∫ z, f z ∂(S.torusLaw hg L t : Measure (UnitAddTorus (Fin 2))))=
      (fun t : Icc (0:ℝ) g.T => S.torusMoment hg L f.toContinuousMap t) := by
    funext t
    exact S.torusLaw_integral hg L t f.toContinuousMap
  rw [he]
  exact continuousOn_iff_continuous_domRestrict.mp (S.torusMoment_continuous hg L f.toContinuousMap)

theorem torusLaw_initial_moments (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (∫ z, f z ∂(S.torusLaw hg L ⟨0,le_rfl,g.positive_T.le⟩ : Measure (UnitAddTorus (Fin 2))))=
      densityTestPairing g.initial.Lx g.initial.Ly g.initial.p
        (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) := by
  rw [S.torusLaw_integral]
  exact (S.continuousMoment_spec hg L _
    (f.continuous.comp (normalizedTorusPoint_continuous _ _))
    (normalized_torus_test_periodic _ _ g.initial.hLx g.initial.hLy f)).2.2.2
end ClassicalSelectedFiniteDensitySequence
end
end LSV
