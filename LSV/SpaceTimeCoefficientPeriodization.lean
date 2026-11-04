import LSV.SpaceTimeCoefficientBounds
import LSV.CoordinatePeriodization

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def coefficientPriceCoordinate : CoefficientSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def coefficientFactorCoordinate : CoefficientSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def coefficientPriceDirection : CoefficientSpace := (0,(1,0))
def coefficientFactorDirection : CoefficientSpace := (0,(0,1))

def cutCoefficientSpace (n : ℕ) (f : CoefficientSpace → ℝ) (z : CoefficientSpace) : ℝ :=
  coefficientFactorCutoff n z.2.1 * coefficientFactorCutoff n z.2.2 * f z

def doubleSpatialPeriodization (L : ℝ) (f : CoefficientSpace → ℝ) : CoefficientSpace → ℝ :=
  coordinatePeriodization L coefficientFactorDirection
    (coordinatePeriodization L coefficientPriceDirection f)

/-- Convolution followed by two spatial cutoffs and periodic joining.
Both spatial coordinates remain present in the input coefficient. -/
def periodicSpaceTimeCoefficient (n : ℕ) (f : CoefficientSpace → ℝ) : CoefficientSpace → ℝ :=
  doubleSpatialPeriodization (2*driftTorusRadius n)
    (cutCoefficientSpace n (coefficientSpaceMollify n f))

theorem cutCoefficientSpace_zero_x (n : ℕ) (f : CoefficientSpace → ℝ) (z : CoefficientSpace)
    (hz : 2*((n:ℝ)+1) ≤ |z.2.1|) : cutCoefficientSpace n f z=0 := by
  have hh : coefficientFactorCutoff n z.2.1=0 := by
    apply Function.notMem_support.mp
    rw [(coefficientFactorCutoff n).support_eq]
    simpa [coefficientFactorCutoff,Metric.mem_ball,Real.norm_eq_abs,not_lt] using hz
  simp only [cutCoefficientSpace,hh,zero_mul]

theorem cutCoefficientSpace_zero_y (n : ℕ) (f : CoefficientSpace → ℝ) (z : CoefficientSpace)
    (hz : 2*((n:ℝ)+1) ≤ |z.2.2|) : cutCoefficientSpace n f z=0 := by
  have hh : coefficientFactorCutoff n z.2.2=0 := by
    apply Function.notMem_support.mp
    rw [(coefficientFactorCutoff n).support_eq]
    simpa [coefficientFactorCutoff,Metric.mem_ball,Real.norm_eq_abs,not_lt] using hz
  simp only [cutCoefficientSpace,hh,mul_zero,zero_mul]

theorem periodicSpaceTimeCoefficient_smooth (n : ℕ) (f : CoefficientSpace → ℝ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (periodicSpaceTimeCoefficient n f) := by
  have hL : 0 < 2*driftTorusRadius n := by have := driftTorusRadius_pos n; positivity
  have hc : ContDiff ℝ ∞ (cutCoefficientSpace n (coefficientSpaceMollify n f)) := by
    exact (((coefficientFactorCutoff n).contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
      ((coefficientFactorCutoff n).contDiff.comp (contDiff_snd.comp contDiff_snd))).mul
      (coefficientSpaceMollify_smooth n f hf)
  have hs := coordinatePeriodization_smooth _ (2*((n:ℝ)+1)) hL coefficientPriceCoordinate
    coefficientPriceDirection (by rfl) _ hc (cutCoefficientSpace_zero_x n _)
  apply coordinatePeriodization_smooth _ (2*((n:ℝ)+1)) hL coefficientFactorCoordinate
    coefficientFactorDirection (by rfl) _ hs
  exact coordinatePeriodization_preserves_zero _ _ coefficientFactorCoordinate
    coefficientPriceDirection (by rfl) _ (cutCoefficientSpace_zero_y n _)

theorem periodicSpaceTimeCoefficient_periodic_x (n : ℕ) (f : CoefficientSpace → ℝ) (t y : ℝ) :
    Function.Periodic (fun x => periodicSpaceTimeCoefficient n f (t,(x,y))) (2*driftTorusRadius n) := by
  intro x
  have hh := coordinatePeriodization_preserves_translate (2*driftTorusRadius n)
    coefficientFactorDirection ((2*driftTorusRadius n) • coefficientPriceDirection)
    (coordinatePeriodization (2*driftTorusRadius n) coefficientPriceDirection
      (cutCoefficientSpace n (coefficientSpaceMollify n f)))
    (coordinatePeriodization_translate _ _ _) (t,(x,y))
  simpa [periodicSpaceTimeCoefficient,doubleSpatialPeriodization,coefficientPriceDirection,
    Prod.smul_mk,smul_eq_mul] using hh

theorem periodicSpaceTimeCoefficient_periodic_y (n : ℕ) (f : CoefficientSpace → ℝ) (t x : ℝ) :
    Function.Periodic (fun y => periodicSpaceTimeCoefficient n f (t,(x,y))) (2*driftTorusRadius n) := by
  intro y
  have hh := coordinatePeriodization_translate (2*driftTorusRadius n) coefficientFactorDirection
    (coordinatePeriodization (2*driftTorusRadius n) coefficientPriceDirection
      (cutCoefficientSpace n (coefficientSpaceMollify n f))) (t,(x,y))
  simpa [periodicSpaceTimeCoefficient,doubleSpatialPeriodization,coefficientFactorDirection,
    Prod.smul_mk,smul_eq_mul] using hh

theorem periodicSpaceTimeCoefficient_eventuallyEq (n : ℕ) (f : CoefficientSpace → ℝ)
    (z : CoefficientSpace) (hx : |z.2.1| ≤ driftTorusRadius n) (hy : |z.2.2| ≤ driftTorusRadius n) :
    periodicSpaceTimeCoefficient n f =ᶠ[𝓝 z] cutCoefficientSpace n (coefficientSpaceMollify n f) := by
  have hL : 0 < 2*driftTorusRadius n := by have := driftTorusRadius_pos n; positivity
  have hmarginx : |coefficientPriceCoordinate z|+2*((n:ℝ)+1) < 2*driftTorusRadius n := by
    change |z.2.1|+2*((n:ℝ)+1) < 2*driftTorusRadius n
    unfold driftTorusRadius at *
    linarith
  have hmarginy : |coefficientFactorCoordinate z|+2*((n:ℝ)+1) < 2*driftTorusRadius n := by
    change |z.2.2|+2*((n:ℝ)+1) < 2*driftTorusRadius n
    unfold driftTorusRadius at *
    linarith
  have hX := coordinatePeriodization_eventuallyEq _ _ hL coefficientPriceCoordinate
    coefficientPriceDirection (by rfl) _
    (cutCoefficientSpace_zero_x n (coefficientSpaceMollify n f)) z hmarginx
  have hY := coordinatePeriodization_eventuallyEq _ _ hL coefficientFactorCoordinate
    coefficientFactorDirection (by rfl) _
    (coordinatePeriodization_preserves_zero (2*driftTorusRadius n) _ coefficientFactorCoordinate
      coefficientPriceDirection (by rfl) _
      (cutCoefficientSpace_zero_y n (coefficientSpaceMollify n f))) z hmarginy
  exact hY.trans hX

theorem periodicSpaceTimeCoefficient_centered_value (n : ℕ) (f : CoefficientSpace → ℝ)
    (z : CoefficientSpace) (hx : |z.2.1| ≤ driftTorusRadius n) (hy : |z.2.2| ≤ driftTorusRadius n) :
    periodicSpaceTimeCoefficient n f z =
      coefficientFactorCutoff n z.2.1 * coefficientFactorCutoff n z.2.2 * coefficientSpaceMollify n f z :=
  (periodicSpaceTimeCoefficient_eventuallyEq n f z hx hy).eq_of_nhds

theorem periodicSpaceTimeCoefficient_centered (n : ℕ) (f : CoefficientSpace → ℝ) (z : CoefficientSpace) :
    ∃ x y : ℝ, |x| ≤ driftTorusRadius n ∧ |y| ≤ driftTorusRadius n ∧ |y| ≤ |z.2.2| ∧
      periodicSpaceTimeCoefficient n f z=periodicSpaceTimeCoefficient n f (z.1,(x,y)) := by
  obtain ⟨x,hx,-,heX⟩ := periodic_value_centered _ (driftTorusRadius_pos n)
    (fun x => periodicSpaceTimeCoefficient n f (z.1,(x,z.2.2)))
    (periodicSpaceTimeCoefficient_periodic_x n f z.1 z.2.2) z.2.1
  obtain ⟨y,hy,hyz,heY⟩ := periodic_value_centered _ (driftTorusRadius_pos n)
    (fun y => periodicSpaceTimeCoefficient n f (z.1,(x,y)))
    (periodicSpaceTimeCoefficient_periodic_y n f z.1 x) z.2.2
  exact ⟨x,y,hx,hy,hyz,heX.trans heY⟩

theorem periodicSpaceTimeCoefficient_ae_tendsto (f : CoefficientSpace → ℝ)
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => periodicSpaceTimeCoefficient n f z) atTop (𝓝 (f z)) := by
  filter_upwards [coefficientSpaceMollify_ae_tendsto f hf] with z hz
  apply hz.congr'
  have hn : ∀ᶠ n : ℕ in atTop, max |z.2.1| |z.2.2| ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hn] with n hn
  have hx : |z.2.1| ≤ (n:ℝ) := (le_max_left _ _).trans hn
  have hy : |z.2.2| ≤ (n:ℝ) := (le_max_right _ _).trans hn
  have hR : (n:ℝ) ≤ driftTorusRadius n := by unfold driftTorusRadius; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [periodicSpaceTimeCoefficient_centered_value n f z (hx.trans hR) (hy.trans hR)]
  have hcut (s : ℝ) (hs : |s| ≤ (n:ℝ)) : coefficientFactorCutoff n s=1 := by
    apply (coefficientFactorCutoff n).one_of_mem_closedBall
    simpa [coefficientFactorCutoff,Metric.mem_closedBall,Real.norm_eq_abs] using
      (show |s| ≤ (n:ℝ)+1 by linarith)
  simp only [hcut z.2.1 hx,hcut z.2.2 hy,one_mul]

end
end LSV
