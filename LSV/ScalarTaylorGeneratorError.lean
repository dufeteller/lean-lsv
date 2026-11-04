import LSV.ScalarEulerIncrementMGF
import Mathlib.Analysis.Calculus.Taylor

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- A second-order Taylor remainder for scalar compact-test arguments. The
regularity is imposed only on the test function, not on the diffusion coefficient. -/
theorem scalar_second_taylor_remainder (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ)
    (B : ℝ) (hB : ∀ x, |iteratedDeriv 3 φ x| ≤ B) (x y : ℝ) :
    |φ y - φ x - deriv φ x * (y-x) - iteratedDeriv 2 φ x * (y-x)^2 / 2|
      ≤ B * |y-x|^3 / 6 := by
  by_cases hxy : x=y
  · subst y; simp
  have hu := uniqueDiffOn_uIcc hxy
  have hd1 : iteratedDerivWithin 1 φ (uIcc x y) x=deriv φ x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.of_le (by norm_num)).contDiffAt
      (left_mem_uIcc)]
    simp
  have hd2 : iteratedDerivWithin 2 φ (uIcc x y) x=iteratedDeriv 2 φ x :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hφ.of_le (by norm_num)).contDiffAt left_mem_uIcc
  have ht : taylorWithinEval φ 2 (uIcc x y) x y=
      φ x+deriv φ x*(y-x)+iteratedDeriv 2 φ x*(y-x)^2/2 := by
    rw [taylorWithinEval_succ φ 1,taylorWithinEval_succ φ 0]
    simp only [taylor_within_zero_eval,hd1,hd2,zero_add,Nat.factorial_zero,
      Nat.factorial_one,Nat.cast_zero,Nat.cast_one,one_mul,inv_one,pow_one,
      smul_eq_mul]
    norm_num
    ring
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=2) hxy hφ.contDiffOn
  rw [ht] at he
  have he' : φ y-φ x-deriv φ x*(y-x)-iteratedDeriv 2 φ x*(y-x)^2/2=
      iteratedDeriv 3 φ z*(y-x)^3/6 := by
    norm_num at he
    linarith
  rw [he',abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hB z) (by positivity)) (by norm_num)

/-- Two-sided exponential moments control a third absolute moment. -/
theorem third_abs_power_le_two_exp (x : ℝ) :
    |x|^3≤6*(Real.exp x+Real.exp (-x)) := by
  have hp := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 3
  norm_num at hp
  have he : Real.exp |x|≤Real.exp x+Real.exp (-x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  linarith

theorem third_lintegral_of_exp_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (q B : ℝ) (hq : 0<q) (hB : 0≤B)
    (hp : (∫⁻ z,ENNReal.ofReal (Real.exp (q*X z)) ∂μ)≤ENNReal.ofReal B)
    (hm : (∫⁻ z,ENNReal.ofReal (Real.exp (-q*X z)) ∂μ)≤ENNReal.ofReal B) :
    (∫⁻ z,ENNReal.ofReal (|X z|^3) ∂μ)≤ENNReal.ofReal (12*B/q^3) := by
  have he (z : Ω) : |X z|^3≤(6/q^3)*(Real.exp (q*X z)+Real.exp (-q*X z)) := by
    have hb := third_abs_power_le_two_exp (q*X z)
    rw [abs_mul,abs_of_pos hq,mul_pow] at hb
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hq 3)).mpr
    calc |X z|^3*q^3=q^3*|X z|^3 := mul_comm _ _
      _ ≤ _ := by simpa only [neg_mul] using hb
  calc (∫⁻ z,ENNReal.ofReal (|X z|^3) ∂μ)
      ≤∫⁻ z,ENNReal.ofReal ((6/q^3)*(Real.exp (q*X z)+Real.exp (-q*X z))) ∂μ :=
        lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (he z))
    _ = ENNReal.ofReal (6/q^3)*
        ((∫⁻ z,ENNReal.ofReal (Real.exp (q*X z)) ∂μ)+
         (∫⁻ z,ENNReal.ofReal (Real.exp (-q*X z)) ∂μ)) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤6/q^3),
        ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      rw [lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal (6/q^3)*(ENNReal.ofReal B+ENNReal.ofReal B) :=
      mul_le_mul' le_rfl (add_le_add hp hm)
    _ = ENNReal.ofReal (12*B/q^3) := by
      rw [← ENNReal.ofReal_add hB hB,
        ← ENNReal.ofReal_mul (by positivity : 0≤6/q^3)]
      congr 1
      ring

namespace OriginalLSVCoefficientValues

/-- The actual time-averaged Euler kernel has an O(h^(3/2)) third absolute
increment moment, uniformly in the initial location and the cell's time. -/
theorem scalarEulerKernel_increment_third_lintegral (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (hT : h≤d.T) (x : ℝ) :
    (∫⁻ y,ENNReal.ofReal (|y-x|^3) ∂d.scalarEulerKernel t h x)≤
      ENNReal.ofReal (12*Real.exp (d.amax/2*(1+Real.sqrt d.T))*h*Real.sqrt h) := by
  let r := (Real.sqrt h)⁻¹
  let B := Real.exp (d.amax/2*(1+Real.sqrt d.T))
  have hr : 0<r := inv_pos.mpr (Real.sqrt_pos.2 hh)
  have hr2 : r^2*h=1 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt hh.le,inv_mul_cancel₀ hh.ne']
  have hr1 : r*h=Real.sqrt h := by
    dsimp [r]
    field_simp
    nlinarith [Real.sq_sqrt hh.le]
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hb (u : ℝ) (hu2 : u^2=r^2) (huabs : |u|=r) :
      (u^2+|u|)/2*(h*d.amax)≤d.amax/2*(1+Real.sqrt d.T) := by
    rw [hu2,huabs]
    calc (r^2+r)/2*(h*d.amax)=d.amax/2*(1+Real.sqrt h) := by
          have he := congrArg (fun z=>d.amax/2*z) (add_mul (r^2) r h)
          rw [hr2,hr1] at he
          nlinarith [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.sqrt_le_sqrt hT) 1) (by positivity)
  have hp := (d.scalarEulerKernel_increment_mgf_bound t h hh x r).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb r rfl (abs_of_pos hr))))
  have hm := (d.scalarEulerKernel_increment_mgf_bound t h hh x (-r)).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (hb (-r) (by ring) (by rw [abs_neg,abs_of_pos hr]))))
  have hf := third_lintegral_of_exp_bounds (d.scalarEulerKernel t h x)
    (fun y=>y-x) (by fun_prop) r B hr (Real.exp_pos _).le hp hm
  convert hf using 1
  congr 1
  have hr3 : r^3*h*Real.sqrt h=1 := by
    dsimp [r]
    have hs := Real.sq_sqrt hh.le
    have hs0 := (Real.sqrt_pos.2 hh).ne'
    field_simp
    nlinarith
  apply (eq_div_iff (ne_of_gt (pow_pos hr 3))).mpr
  change 12*B*h*Real.sqrt h*r^3=12*B
  calc 12*B*h*Real.sqrt h*r^3=12*B*(r^3*h*Real.sqrt h) := by ring
    _ = 12*B := by rw [hr3,mul_one]

theorem scalarEulerKernel_increment_third_integrable (d : OriginalLSVCoefficientValues)
    (t h x : ℝ) : Integrable (fun y=>|y-x|^3) (d.scalarEulerKernel t h x) := by
  have hi := (d.scalarEulerKernel_increment_exp_integrable t h x 1).add
    (d.scalarEulerKernel_increment_exp_integrable t h x (-1))
  refine Integrable.mono' (hi.const_mul 6) (by fun_prop) ?_
  exact ae_of_all _ (fun y=>by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤|y-x|^3),one_mul,
      neg_one_mul,Pi.add_apply] using third_abs_power_le_two_exp (y-x))

theorem scalarEulerKernel_increment_third_moment (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (hT : h≤d.T) (x : ℝ) :
    (∫ y,|y-x|^3 ∂d.scalarEulerKernel t h x)≤
      12*Real.exp (d.amax/2*(1+Real.sqrt d.T))*h*Real.sqrt h := by
  have he := ofReal_integral_eq_lintegral_ofReal
    (d.scalarEulerKernel_increment_third_integrable t h x)
    (ae_of_all _ (fun y=>by positivity))
  have hb := d.scalarEulerKernel_increment_third_lintegral t h hh hT x
  rw [← he] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

end OriginalLSVCoefficientValues
end
end LSV
