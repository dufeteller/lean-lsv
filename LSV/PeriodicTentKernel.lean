import LSV.TorusWrappedTranslations

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Continuous triangular bump measured in the actual physical circle. -/
def periodicTent (L r x : ℝ) : ℝ := max (1-‖(x : AddCircle L)‖/r) 0

def periodicTentMass (L r : ℝ) : ℝ := ∫ x in Icc 0 L, periodicTent L r x

def periodicTentKernel (L r x : ℝ) : ℝ := periodicTent L r x/periodicTentMass L r

theorem periodicTent_continuous (L r : ℝ) : Continuous (periodicTent L r) :=
  (continuous_const.sub ((AddCircle.continuous_mk' L).norm.div_const r)).max continuous_const

theorem periodicTent_nonnegative (L r x : ℝ) : 0 ≤ periodicTent L r x := le_max_right _ _

theorem periodicTent_zero (L r : ℝ) : periodicTent L r 0=1 := by simp [periodicTent]

theorem periodicTent_periodic (L r : ℝ) : Function.Periodic (periodicTent L r) L := by
  intro x
  simp only [periodicTent,AddCircle.coe_add_period]

/-- Positivity of the normalizer follows from continuity and the actual
value at zero, rather than a separate positive-integral assumption. -/
theorem periodicTentMass_positive (L r : ℝ) (hL : 0 < L) : 0 < periodicTentMass L r := by
  have hh := intervalIntegral.integral_pos hL (periodicTent_continuous L r).continuousOn
    (fun x _ => periodicTent_nonnegative L r x) ⟨0,⟨le_rfl,hL.le⟩,by rw [periodicTent_zero]; norm_num⟩
  rw [intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc] at hh
  exact hh

theorem periodicTentKernel_continuous (L r : ℝ) : Continuous (periodicTentKernel L r) :=
  (periodicTent_continuous L r).div_const _

theorem periodicTentKernel_periodic (L r : ℝ) : Function.Periodic (periodicTentKernel L r) L := by
  intro x
  unfold periodicTentKernel
  rw [periodicTent_periodic L r x]

theorem periodicTentKernel_nonnegative (L r : ℝ) (hL : 0 < L) (x : ℝ) :
    0 ≤ periodicTentKernel L r x :=
  div_nonneg (periodicTent_nonnegative L r x) (periodicTentMass_positive L r hL).le

theorem periodicTentKernel_integral (L r : ℝ) (hL : 0 < L) :
    (∫ x in Icc 0 L, periodicTentKernel L r x)=1 := by
  unfold periodicTentKernel
  rw [integral_div]
  exact div_self (ne_of_gt (periodicTentMass_positive L r hL))

theorem periodicTentKernel_eq_zero (L r : ℝ) (hr : 0 < r) (x : ℝ)
    (hx : r ≤ ‖(x : AddCircle L)‖) : periodicTentKernel L r x=0 := by
  have hh : 1 ≤ ‖(x : AddCircle L)‖/r := (le_div_iff₀ hr).mpr (by simpa using hx)
  simp only [periodicTentKernel,periodicTent,max_eq_right (by linarith : 1-‖(x : AddCircle L)‖/r ≤ 0),zero_div]

theorem periodicTentKernel_norm_weight (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (x : ℝ) :
    periodicTentKernel L r x*‖(x : AddCircle L)‖ ≤ r*periodicTentKernel L r x := by
  by_cases hx : ‖(x : AddCircle L)‖ < r
  · have hh := mul_le_mul_of_nonneg_left hx.le (periodicTentKernel_nonnegative L r hL x)
    nlinarith
  · rw [periodicTentKernel_eq_zero L r hr x (le_of_not_gt hx)]
    simp

/-- Rectangular positive approximate-identity kernel. Its mass and
localisation are proved for ordinary, unnormalised Lebesgue periods. -/
def periodicProductKernel (Lx Ly r : ℝ) (z : ℝ × ℝ) : ℝ :=
  periodicTentKernel Lx r z.1*periodicTentKernel Ly r z.2

theorem periodicProductKernel_continuous (Lx Ly r : ℝ) : Continuous (periodicProductKernel Lx Ly r) :=
  ((periodicTentKernel_continuous Lx r).comp continuous_fst).mul
    ((periodicTentKernel_continuous Ly r).comp continuous_snd)

theorem periodicProductKernel_periodic (Lx Ly r : ℝ) : PeriodicXY (periodicProductKernel Lx Ly r) Lx Ly := by
  constructor
  · intro y x
    simp only [periodicProductKernel,periodicTentKernel_periodic Lx r x]
  · intro x y
    simp only [periodicProductKernel,periodicTentKernel_periodic Ly r y]

theorem periodicProductKernel_nonnegative (Lx Ly r : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (z : ℝ × ℝ) : 0 ≤ periodicProductKernel Lx Ly r z :=
  mul_nonneg (periodicTentKernel_nonnegative Lx r hLx z.1) (periodicTentKernel_nonnegative Ly r hLy z.2)

theorem periodicProductKernel_integral (Lx Ly r : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    rectIntegral Lx Ly (fun x y => periodicProductKernel Lx Ly r (x,y))=1 := by
  unfold rectIntegral periodicProductKernel
  simp_rw [integral_const_mul,periodicTentKernel_integral Ly r hLy,mul_one]
  exact periodicTentKernel_integral Lx r hLx

theorem periodicProductKernel_norm_weight (Lx Ly r : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hr : 0 < r) (z : ℝ × ℝ) :
    periodicProductKernel Lx Ly r z*(‖(z.1 : AddCircle Lx)‖+‖(z.2 : AddCircle Ly)‖) ≤
      2*r*periodicProductKernel Lx Ly r z := by
  have hx := mul_le_mul_of_nonneg_right (periodicTentKernel_norm_weight Lx r hLx hr z.1)
    (periodicTentKernel_nonnegative Ly r hLy z.2)
  have hy := mul_le_mul_of_nonneg_left (periodicTentKernel_norm_weight Ly r hLy hr z.2)
    (periodicTentKernel_nonnegative Lx r hLx z.1)
  dsimp [periodicProductKernel]
  nlinarith
end
end LSV
