import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem one_add_nonnegative_pow_le (u : ℝ) (hu : 0≤u) (N : ℕ) :
    (1+u)^N≤(2:ℝ)^N*(1+u^N) := by
  by_cases h : u≤1
  · have hp : (1+u)^N≤(2:ℝ)^N := pow_le_pow_left₀ (by positivity) (by linarith) N
    exact hp.trans (by nlinarith [pow_nonneg hu N,pow_nonneg (by norm_num : (0:ℝ)≤2) N])
  · have hp : (1+u)^N≤(2*u)^N :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge h]) N
    rw [mul_pow] at hp
    exact hp.trans (by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) N])

/-- A one-dimensional polynomial with an added constant is integrable
against every strictly decaying Gaussian. -/
theorem real_one_add_abs_polynomial_gaussian_integrable (N : ℕ) (c : ℝ) (hc : 0<c) :
    Integrable (fun x : ℝ=>(1+|x|)^N*Real.exp (-c*x^2)) volume := by
  have hp : Integrable (fun x : ℝ=>|x|^N*Real.exp (-c*x^2)) volume := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hc
      (show (-1:ℝ)<(N:ℝ) by have h:=Nat.cast_nonneg (α:=ℝ) N;linarith)).norm
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_pos (Real.exp_pos _)] using h
  have hg:=integrable_exp_neg_mul_sq hc
  apply ((hg.add hp).const_mul ((2:ℝ)^N)).mono' (by fun_prop)
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_of_nonneg (by positivity)]
    have hh:=mul_le_mul_of_nonneg_right (one_add_nonnegative_pow_le |x| (abs_nonneg x) N)
      (Real.exp_pos (-c*x^2)).le
    convert hh using 1 <;> simp only [Pi.add_apply] <;> ring)

/-- An explicit product majorant for the product norm on the plane.
The exponent is split between the two coordinates; no Euclidean-norm
identification is assumed. -/
theorem planar_polynomial_gaussian_product_bound (N : ℕ) (c : ℝ) (hc : 0≤c)
    (z : ℝ×ℝ) :
    (1+‖z‖)^N*Real.exp (-c*‖z‖^2)≤
      ((1+|z.1|)^N*Real.exp (-(c/2)*z.1^2))*
        ((1+|z.2|)^N*Real.exp (-(c/2)*z.2^2)) := by
  have hx : |z.1|≤‖z‖:=by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have hy : |z.2|≤‖z‖:=by simpa only [Real.norm_eq_abs] using norm_snd_le z
  have hx2 : z.1^2≤‖z‖^2:=by nlinarith [sq_abs z.1,abs_nonneg z.1,norm_nonneg z]
  have hy2 : z.2^2≤‖z‖^2:=by nlinarith [sq_abs z.2,abs_nonneg z.2,norm_nonneg z]
  have hn : ‖z‖≤|z.1|+|z.2| := by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨le_add_of_nonneg_right (abs_nonneg _),le_add_of_nonneg_left (abs_nonneg _)⟩
  have hp : (1+‖z‖)^N≤(1+|z.1|)^N*(1+|z.2|)^N := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (abs_nonneg z.1) (abs_nonneg z.2)]
  have he : Real.exp (-c*‖z‖^2)≤
      Real.exp (-(c/2)*z.1^2)*Real.exp (-(c/2)*z.2^2) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hx2),mul_nonneg hc (sub_nonneg.mpr hy2)]
  have hh:=mul_le_mul hp he (Real.exp_pos _).le (by positivity)
  convert hh using 1 <;> ring

/-- Integrable envelopes on the actual plane, for every finite natural
polynomial degree and every positive Gaussian decay rate. -/
theorem planar_polynomial_gaussian_integrable (N : ℕ) (c : ℝ) (hc : 0<c) :
    Integrable (fun z : ℝ×ℝ=>(1+‖z‖)^N*Real.exp (-c*‖z‖^2)) volume := by
  have hi:=real_one_add_abs_polynomial_gaussian_integrable N (c/2) (by positivity)
  apply (hi.mul_prod hi).mono' (by fun_prop)
  exact ae_of_all _ (fun z=>by
    rw [Real.norm_of_nonneg (by positivity)]
    exact planar_polynomial_gaussian_product_bound N c hc.le z)

theorem planar_polynomial_gaussian_const_integrable (C : ℝ) (N : ℕ) (c : ℝ) (hc : 0<c) :
    Integrable (fun z : ℝ×ℝ=>C*(1+‖z‖)^N*Real.exp (-c*‖z‖^2)) volume := by
  simpa only [mul_assoc] using (planar_polynomial_gaussian_integrable N c hc).const_mul C

/-- Extra powers such as the cubic translation weight in the Taylor
remainder do not require a new hypothesis. -/
theorem planar_polynomial_gaussian_weighted_integrable (m N : ℕ) (c : ℝ) (hc : 0<c) :
    Integrable (fun z : ℝ×ℝ=>‖z‖^m*(1+‖z‖)^N*Real.exp (-c*‖z‖^2)) volume := by
  apply (planar_polynomial_gaussian_integrable (m+N) c hc).mono' (by fun_prop)
  exact ae_of_all _ (fun z=>by
    rw [Real.norm_of_nonneg (by positivity),pow_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith : ‖z‖≤1+‖z‖) m) (by positivity))
      (Real.exp_pos _).le)

theorem planar_polynomial_gaussian_cubic_integrable (C : ℝ) (N : ℕ) (c : ℝ) (hc : 0<c) :
    Integrable (fun z : ℝ×ℝ=>‖z‖^3*(C*(1+‖z‖)^N*Real.exp (-c*‖z‖^2))) volume := by
  convert (planar_polynomial_gaussian_weighted_integrable 3 N c hc).const_mul C using 1
  funext z
  ring

end
end LSV
