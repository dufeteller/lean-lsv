import LSV.LocalWeakComposition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- A bounded continuous derivative agreeing with the derivative of x^r
on [0,N]. Negative inputs are flattened at zero. -/
def scalarPowerCutDerivative (r N x : ℝ) : ℝ := r*(max (min x N) 0)^(r-1)

def scalarPowerCut (r N x : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..x, scalarPowerCutDerivative r N s

theorem scalarPowerCutDerivative_continuous (r N : ℝ) (hr : 1<r) :
    Continuous (scalarPowerCutDerivative r N) := by
  exact continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
    ((continuous_id.min continuous_const).max continuous_const))

theorem scalarPowerCut_hasDerivAt (r N : ℝ) (hr : 1<r) (x : ℝ) :
    HasDerivAt (scalarPowerCut r N) (scalarPowerCutDerivative r N x) x := by
  have hc:=scalarPowerCutDerivative_continuous r N hr
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem scalarPowerCutDerivative_nonneg (r N x : ℝ) (hr : 1<r) :
    0≤scalarPowerCutDerivative r N x := by
  unfold scalarPowerCutDerivative
  exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right _ _) _)

theorem scalarPowerCutDerivative_bound (r N : ℝ) (hr : 1<r) (hN : 0≤N) (x : ℝ) :
    |scalarPowerCutDerivative r N x|≤r*N^(r-1) := by
  rw [abs_of_nonneg (scalarPowerCutDerivative_nonneg r N x hr)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le (min_le_right _ _) hN) (by linarith)

theorem scalarPowerCutDerivative_le_power (r N x : ℝ) (hr : 1<r) (hx : 0≤x) :
    scalarPowerCutDerivative r N x≤r*x^(r-1) := by
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le (min_le_left _ _) hx) (by linarith)

theorem scalarPowerCutDerivative_eq (r N x : ℝ) (hx : 0≤x) (hxN : x≤N) :
    scalarPowerCutDerivative r N x=r*x^(r-1) := by
  simp only [scalarPowerCutDerivative,min_eq_left hxN,max_eq_left hx]

theorem scalarPowerCut_eq (r N x : ℝ) (hr : 1<r) (hx : 0≤x) (hxN : x≤N) :
    scalarPowerCut r N x=x^r := by
  unfold scalarPowerCut
  have he : (∫ s in (0:ℝ)..x,scalarPowerCutDerivative r N s)=
      ∫ s in (0:ℝ)..x,r*s^(r-1) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hx] at hs
    exact scalarPowerCutDerivative_eq r N s hs.1 (hs.2.trans hxN)
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _=>Real.hasDerivAt_rpow_const (Or.inr hr.le))
    ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).intervalIntegrable _ _),
    Real.zero_rpow (by linarith : r≠0),sub_zero]

theorem scalarPowerCut_nonneg_le (r N x : ℝ) (hr : 1<r) (hx : 0≤x) :
    0≤scalarPowerCut r N x ∧ scalarPowerCut r N x≤x^r := by
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall hx
      (fun s=>scalarPowerCutDerivative_nonneg r N s hr)
  · have hm:=intervalIntegral.integral_mono_on (μ:=volume) hx
      ((scalarPowerCutDerivative_continuous r N hr).intervalIntegrable 0 x)
      ((continuous_const.mul (Real.continuous_rpow_const (by linarith : 0≤r-1))).intervalIntegrable 0 x)
      (fun s hs=>scalarPowerCutDerivative_le_power r N s hr hs.1)
    have he : (∫ s in (0:ℝ)..x,r*s^(r-1))=x^r := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _=>Real.hasDerivAt_rpow_const (Or.inr hr.le))
        ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).intervalIntegrable _ _),
        Real.zero_rpow (by linarith : r≠0),sub_zero]
    exact hm.trans_eq he

end
end LSV
