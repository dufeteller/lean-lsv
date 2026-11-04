import LSV.ConstructedContinuousMomentFunctional
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Set Filter
open scoped Topology CompactlySupported
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A continuous test on the compact normalized torus has a genuinely
periodic lift with the ORIGINAL periods. -/
theorem normalized_torus_test_periodic (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (f : C(UnitAddTorus (Fin 2),ℝ)) :
    PeriodicXY (fun z => f (normalizedTorusPoint Lx Ly z)) Lx Ly := by
  have hx (x y : ℝ) : normalizedTorusPoint Lx Ly (x+Lx,y)=normalizedTorusPoint Lx Ly (x,y) := by
    funext i
    fin_cases i <;> simp [normalizedTorusPoint,add_div,div_self (ne_of_gt hLx),AddCircle.coe_add_period]
  have hy (x y : ℝ) : normalizedTorusPoint Lx Ly (x,y+Ly)=normalizedTorusPoint Lx Ly (x,y) := by
    funext i
    fin_cases i <;> simp [normalizedTorusPoint,add_div,div_self (ne_of_gt hLy),AddCircle.coe_add_period]
  exact ⟨fun y x => congrArg f (hx x y),fun x y => congrArg f (hy x y)⟩

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def torusMoment (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (f : C(UnitAddTorus (Fin 2),ℝ)) (t : ℝ) : ℝ :=
  S.continuousMoment hg L (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z))
    (f.continuous.comp (normalizedTorusPoint_continuous _ _))
    (normalized_torus_test_periodic _ _ g.initial.hLx g.initial.hLy f) t

theorem torusMoment_continuous (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (f : C(UnitAddTorus (Fin 2),ℝ)) : ContinuousOn (S.torusMoment hg L f) (Icc 0 g.T) :=
  (S.continuousMoment_spec hg L _
    (f.continuous.comp (normalizedTorusPoint_continuous _ _))
    (normalized_torus_test_periodic _ _ g.initial.hLx g.initial.hLy f)).1

/-- The positive linear functional is BUILT from the actual selected finite
systems, not supplied as an existence hypothesis. -/
def torusMomentFunctional (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) : C_c(UnitAddTorus (Fin 2),ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => S.torusMoment hg L f.toContinuousMap t
      map_add' := by
        intro f h
        exact S.continuousMoment_add hg L _ _ _ _ _ _ _ t ht
      map_smul' := by
        intro c f
        exact S.continuousMoment_const_mul hg L c _ _ _ _ t ht }
    (by
      intro f hf
      apply S.continuousMoment_nonnegative hg L _
        (f.continuous.comp (normalizedTorusPoint_continuous _ _))
        (normalized_torus_test_periodic _ _ g.initial.hLx g.initial.hLy f.toContinuousMap) _ t ht
      intro z
      exact hf (normalizedTorusPoint g.initial.Lx g.initial.Ly z))

theorem torusMomentFunctional_one (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    S.torusMomentFunctional hg L t ht (CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const (UnitAddTorus (Fin 2)) (1:ℝ)))=1 := by
  exact S.continuousMoment_one hg L ⟨fun _ _ => rfl,fun _ _ => rfl⟩ t ht
end SelectedFiniteDensitySequence
end
end LSV
