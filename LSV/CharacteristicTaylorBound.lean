import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open scoped BigOperators
set_option autoImplicit false
namespace LSV

/-- Global cubic remainder for a characteristic exponential. The bound
requires only a third moment, with no exponential integrability assumption. -/
theorem characteristic_exp_quadratic_remainder (x : ℝ) :
    ‖Complex.exp (Complex.I*x)-(1+Complex.I*x-(x:ℂ)^2/2)‖≤4*|x|^3 := by
  have hn : ‖Complex.I*(x:ℂ)‖=|x| := by simp [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases hx : |x|≤1
  · have hs : (∑ m∈Finset.range 3,(Complex.I*(x:ℂ))^m/(m.factorial:ℂ))=
        1+Complex.I*x-(x:ℂ)^2/2 := by
      norm_num [Finset.sum_range_succ,mul_pow,Complex.I_sq]
      ring
    have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I*x) 3
    rw [hs,hn] at he
    have hb := (Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le
    have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg (abs_nonneg x) 3)
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have hx : 1≤|x| := le_of_not_ge hx
    have hb : ‖Complex.exp (Complex.I*x)-(1+Complex.I*x-(x:ℂ)^2/2)‖≤
        2+|x|+|x|^2/2 := by
      calc
        _ ≤ ‖Complex.exp (Complex.I*x)‖+‖1+Complex.I*x-(x:ℂ)^2/2‖ := norm_sub_le _ _
        _ ≤ 1+(‖(1:ℂ)+Complex.I*x‖+‖(x:ℂ)^2/2‖) := by
          rw [Complex.norm_exp_I_mul_ofReal]
          exact add_le_add le_rfl (norm_sub_le _ _)
        _ ≤ 1+((‖(1:ℂ)‖+‖Complex.I*x‖)+‖(x:ℂ)^2/2‖) := by
          exact add_le_add le_rfl (add_le_add (norm_add_le _ _) le_rfl)
        _ = _ := by
          simp only [norm_one,hn,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
          norm_num
          ring
    have h2 : |x|≤|x|^2 := by nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
    have h3 : |x|^2≤|x|^3 := by nlinarith [mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr hx)]
    linarith

end LSV
