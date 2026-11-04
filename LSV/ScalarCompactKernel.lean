import LSV.ScalarPeriodicSmoothing
import LSV.ScalarDistributionMollifier
import LSV.CoordinatePeriodization
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A fixed normalized bump is dilated, so its derivative moments have an
explicit scaling law. The radius is independent of the original coefficients. -/
def scalarScaledBump (δ : ℝ) (x : ℝ) : ℝ := entropyScalarKernel 0 (x/δ)/δ

theorem scalarScaledBump_smooth (δ : ℝ) : ContDiff ℝ ∞ (scalarScaledBump δ) :=
  ((entropyScalarKernel_smooth 0).comp (contDiff_id.div_const δ)).div_const δ

theorem scalarScaledBump_nonnegative (δ : ℝ) (hδ : 0<δ) (x : ℝ) :
    0≤scalarScaledBump δ x := div_nonneg (entropyScalarKernel_nonnegative 0 _) hδ.le

theorem scalarScaledBump_zero (δ : ℝ) (hδ : 0<δ) (x : ℝ) (hx : δ≤|x|) :
    scalarScaledBump δ x=0 := by
  have he : entropyScalarKernel 0 (x/δ)=0 := by
    apply Function.notMem_support.mp
    rw [entropyScalarKernel,(entropyScalarBump 0).support_normed_eq]
    simp only [Metric.mem_ball,dist_zero_right,entropyScalarBump,Nat.cast_zero,zero_add,div_one]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hδ]
    exact not_lt.mpr ((le_div_iff₀ hδ).mpr (by simpa using hx))
  simp [scalarScaledBump,he]

theorem scalarScaledBump_integrable (δ : ℝ) (hδ : 0<δ) : Integrable (scalarScaledBump δ) := by
  have hi := (entropyScalarBump 0).integrable_normed (μ := volume)
  change Integrable (fun x => entropyScalarKernel 0 (x/δ)/δ)
  simpa only [entropyScalarKernel,div_eq_mul_inv,mul_comm] using
    (hi.comp_mul_left' (inv_ne_zero hδ.ne')).div_const δ

theorem scalarScaledBump_mass (δ : ℝ) (hδ : 0<δ) : (∫ x, scalarScaledBump δ x)=1 := by
  change (∫ x, entropyScalarKernel 0 (x/δ)/δ)=1
  rw [integral_div]
  simp only [div_eq_mul_inv]
  rw [Measure.integral_comp_mul_right,inv_inv,abs_of_pos hδ,smul_eq_mul]
  have hm : (∫ x, entropyScalarKernel 0 x)=1 := (entropyScalarBump 0).integral_normed
  rw [hm,mul_one,mul_inv_cancel₀ hδ.ne']

theorem scalarScaledBump_deriv (δ : ℝ) (x : ℝ) :
    deriv (scalarScaledBump δ) x=deriv (entropyScalarKernel 0) (x/δ)/δ^2 := by
  have hd := (((entropyScalarKernel_smooth 0).differentiable (by simp) (x/δ)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const δ)).div_const δ
  calc
    _ = (deriv (entropyScalarKernel 0) (x/δ)*(1/δ))/δ := hd.deriv
    _ = _ := by ring

/-- Periodize only after spatial dilation. -/
def scalarCompactKernel (L δ : ℝ) (hL : 0<L) (hδ : 0<δ) : ScalarPeriodicKernel L where
  value := coordinatePeriodization L (1:ℝ) (scalarScaledBump δ)
  smooth := coordinatePeriodization_smooth L δ hL (ContinuousLinearMap.id ℝ ℝ) 1 rfl
    _ (scalarScaledBump_smooth δ) (fun x hx => scalarScaledBump_zero δ hδ x hx)
  periodic := by
    intro x
    simpa only [smul_eq_mul,mul_one] using
      coordinatePeriodization_translate L (1:ℝ) (scalarScaledBump δ) x

theorem scalarCompactKernel_centered (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hsmall : δ<L/2) (x : ℝ) (hx : |x|≤L/2) :
    (scalarCompactKernel L δ hL hδ).value x=scalarScaledBump δ x := by
  exact coordinatePeriodization_eq_of_margin L δ hL (ContinuousLinearMap.id ℝ ℝ)
    1 rfl _ (fun y hy => scalarScaledBump_zero δ hδ y hy) x (by simpa using (show |x|+δ<L by linarith))

theorem scalarCompactKernel_deriv_centered (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hsmall : δ<L/2) (x : ℝ) (hx : |x|≤L/2) :
    (scalarCompactKernel L δ hL hδ).derivative.value x=deriv (scalarScaledBump δ) x := by
  have he := coordinatePeriodization_eventuallyEq L δ hL (ContinuousLinearMap.id ℝ ℝ)
    1 rfl (scalarScaledBump δ) (fun y hy => scalarScaledBump_zero δ hδ y hy) x
      (show |x|+δ<L by linarith)
  exact he.deriv_eq

theorem scalarCompactKernel_nonnegative (L δ : ℝ) (hL : 0<L) (hδ : 0<δ) (x : ℝ) :
    0≤(scalarCompactKernel L δ hL hδ).value x :=
  tsum_nonneg (fun _ => scalarScaledBump_nonnegative δ hδ _)

theorem scalarCompactKernel_mass (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hsmall : δ<L/2) : (∫ x in Icc 0 L, (scalarCompactKernel L δ hL hδ).value x)=1 := by
  let K := scalarCompactKernel L δ hL hδ
  have hc : (∫ x in Icc (-(L/2)) (L/2), K.value x)=
      ∫ x in Icc (-(L/2)) (L/2), scalarScaledBump δ x := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact scalarCompactKernel_centered L δ hL hδ hsmall x (abs_le.mpr hx)
  have hl : (∫ x in Icc (-(L/2)) (L/2), scalarScaledBump δ x)=1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,scalarScaledBump_mass δ hδ]
    intro x hx
    exact scalarScaledBump_zero δ hδ x
      (hsmall.le.trans (le_of_not_ge (fun h => hx (abs_le.mp h))))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le]
  have hp := K.periodic.intervalIntegral_add_eq 0 (-(L/2))
  rw [zero_add,show -(L/2)+L=L/2 by ring] at hp
  rw [hp,intervalIntegral.integral_of_le (by linarith : -(L/2)≤L/2),
    ← integral_Icc_eq_integral_Ioc,hc,hl]

theorem scalarCompactKernel_shift_mass (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hsmall : δ<L/2) (c : ℝ) :
    (∫ x in Icc 0 L, (scalarCompactKernel L δ hL hδ).value (x-c))=1 := by
  let K := scalarCompactKernel L δ hL hδ
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_sub_right]
  have hp := K.periodic.intervalIntegral_add_eq (-c) 0
  rw [zero_add,show -c+L=L-c by ring] at hp
  simpa only [zero_sub] using hp.trans (by
    simpa only [intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc] using
      scalarCompactKernel_mass L δ hL hδ hsmall)

end
end LSV
