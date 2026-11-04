import LSV.TorusCovarianceCoefficients
import LSV.Classical.ActualTorusFactorCoefficients

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def torusFactorDiffusion (S : ClassicalSelectedFiniteDensitySequence g) : ℝ × UnitAddTorus (Fin 2) → ℝ :=
  quotientBorelField g.initial.Lx g.initial.Ly g.timeFactorDiffusion

def torusFactorDrift (S : ClassicalSelectedFiniteDensitySequence g) : ℝ × UnitAddTorus (Fin 2) → ℝ :=
  quotientBorelField g.initial.Lx g.initial.Ly g.timeFactorDrift

def torusMixedCovariance (L : S.StrongDensityLimit) : ℝ × UnitAddTorus (Fin 2) → ℝ :=
  quotientBorelField g.initial.Lx g.initial.Ly (S.rectangularMixedCovariance L)

theorem torusFactorDiffusion_measurable (hg : g.SmoothFactorTimeProfile) : Measurable S.torusFactorDiffusion :=
  quotientBorelField_measurable _ _ _ (timeFactorDiffusion_measurable hg)

theorem torusFactorDrift_measurable (hg : g.SmoothFactorTimeProfile) : Measurable S.torusFactorDrift :=
  quotientBorelField_measurable _ _ _ (timeFactorDrift_measurable hg)

theorem torusMixedCovariance_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Measurable (S.torusMixedCovariance L) :=
  quotientBorelField_measurable _ _ _ (S.rectangularMixedCovariance_measurable hg L)

theorem torusFactorDiffusion_law_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable S.torusFactorDiffusion (S.lawOccupation hg L) :=
  (S.quotientField_integrable_iff hg L _ (timeFactorDiffusion_measurable hg)).mpr
    (S.timeFactorDiffusion_weighted_integrable hg L)

theorem torusFactorDrift_law_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable S.torusFactorDrift (S.lawOccupation hg L) :=
  (S.quotientField_integrable_iff hg L _ (timeFactorDrift_measurable hg)).mpr
    (S.timeFactorDrift_weighted_integrable hg L)

theorem torusMixedCovariance_law_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.torusMixedCovariance L) (S.lawOccupation hg L) :=
  (S.quotientField_integrable_iff hg L _ (S.rectangularMixedCovariance_measurable hg L)).mpr
    (S.rectangularMixedCovariance_weighted_integrable hg L)

/-- Positive semidefiniteness in physical coordinates, with the correlation
bound taken from the ORIGINAL scalar-stage data. -/
theorem rectangular_covariance_quadratic_nonnegative (L : S.StrongDensityLimit)
    (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 g.T) (u v : ℝ) :
    0 ≤ S.rectangularEffectiveVariance L w*u^2+
      2*S.rectangularMixedCovariance L w*u*v+g.timeFactorDiffusion w*v^2 := by
  let A := S.rectangularEffectiveVariance L w
  let r := g.timeRho w
  let e := g.timeEta (w.1,w.2.2)
  have hA : 0 ≤ A := (S.rectangularEffectiveVariance_positive L w).le
  have hr : |r| ≤ 1 := (g.correlation w.1 ht w.2).trans g.rhoStar_lt_one.le
  have hr2 : 0 ≤ 1-r^2 := by
    have hlo := (abs_le.mp hr).1
    have hhi := (abs_le.mp hr).2
    nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ 1+r by linarith)]
  have hs := Real.sq_sqrt hA
  have heq : S.rectangularEffectiveVariance L w*u^2+
      2*S.rectangularMixedCovariance L w*u*v+g.timeFactorDiffusion w*v^2 =
      (Real.sqrt A*u+r*e*v)^2+(1-r^2)*(e*v)^2 := by
    change A*u^2+2*(r*e*Real.sqrt A)*u*v+e^2*v^2=_
    nlinarith [sq_nonneg (Real.sqrt A*u+r*e*v)]
  rw [heq]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hr2 (sq_nonneg _))

theorem torus_covariance_quadratic_nonnegative (L : S.StrongDensityLimit)
    (w : ℝ × UnitAddTorus (Fin 2)) (ht : w.1 ∈ Icc 0 g.T) (u v : ℝ) :
    0 ≤ S.torusEffectiveVariance L w*u^2+
      2*S.torusMixedCovariance L w*u*v+S.torusFactorDiffusion w*v^2 :=
  S.rectangular_covariance_quadratic_nonnegative L
    (w.1,torusRectangleRepresentative g.initial.Lx g.initial.Ly w.2) ht u v
end ClassicalSelectedFiniteDensitySequence
end
end LSV
