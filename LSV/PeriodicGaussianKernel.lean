import LSV.TorusData
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Unnormalised Gaussian periodisation, with unit period. -/
def unitGaussianSum (a x : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-a*(x+(k:ℝ))^2)

/-- A holomorphic expression for the same sum gives smoothness without
postulating termwise differentiability of an infinite series. -/
def complexGaussianSum (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a:ℂ)*z^2)*jacobiTheta₂ (Complex.I*a*z/Real.pi) (Complex.I*a/Real.pi)

theorem gaussianTheta_parameter (a : ℝ) (ha : 0 < a) :
    0 < (Complex.I*a/Real.pi).im := by
  simpa using div_pos ha Real.pi_pos

theorem gaussianTheta_term (a x : ℝ) (k : ℤ) :
    Complex.exp (-(a:ℂ)*(x:ℂ)^2)*
      jacobiTheta₂_term k (Complex.I*a*x/Real.pi) (Complex.I*a/Real.pi) =
      (Real.exp (-a*(x+(k:ℝ))^2):ℂ) := by
  rw [jacobiTheta₂_term,← Complex.exp_add,Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

theorem unitGaussianSum_hasSum (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasSum (fun k : ℤ => Real.exp (-a*(x+(k:ℝ))^2)) (complexGaussianSum a x).re := by
  have h := (hasSum_jacobiTheta₂_term (Complex.I*a*x/Real.pi)
    (gaussianTheta_parameter a ha)).mul_left (Complex.exp (-(a:ℂ)*(x:ℂ)^2))
  simp_rw [gaussianTheta_term] at h
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, complexGaussianSum] using Complex.reCLM.hasSum h

theorem unitGaussianSum_eq_complex (a : ℝ) (ha : 0 < a) (x : ℝ) :
    unitGaussianSum a x=(complexGaussianSum a x).re := (unitGaussianSum_hasSum a ha x).tsum_eq

theorem unitGaussianSum_summable (a : ℝ) (ha : 0 < a) (x : ℝ) :
    Summable (fun k : ℤ => Real.exp (-a*(x+(k:ℝ))^2)) := (unitGaussianSum_hasSum a ha x).summable

theorem complexGaussianSum_differentiable (a : ℝ) (ha : 0 < a) :
    Differentiable ℂ (complexGaussianSum a) := by
  intro z
  apply DifferentiableAt.mul (by fun_prop)
  exact (differentiableAt_jacobiTheta₂_fst _ (gaussianTheta_parameter a ha)).comp z (by fun_prop)

theorem unitGaussianSum_smooth (a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (unitGaussianSum a) := by
  have he : unitGaussianSum a=(fun x : ℝ => (complexGaussianSum a x).re) :=
    funext (unitGaussianSum_eq_complex a ha)
  rw [he]
  exact (complexGaussianSum_differentiable a ha).contDiff.real_of_complex

theorem unitGaussianSum_positive (a : ℝ) (ha : 0 < a) (x : ℝ) : 0 < unitGaussianSum a x := by
  apply (Real.exp_pos (-a*x^2)).trans_le
  have h := (unitGaussianSum_summable a ha x).le_tsum 0 (fun k _ => (Real.exp_pos _).le)
  simpa only [Int.cast_zero,add_zero,unitGaussianSum] using h

theorem unitGaussianSum_periodic (a : ℝ) : Function.Periodic (unitGaussianSum a) 1 := by
  intro x
  change (∑' k : ℤ, Real.exp (-a*((x+1)+(k:ℝ))^2))=∑' k : ℤ, Real.exp (-a*(x+(k:ℝ))^2)
  calc
    _ = ∑' k : ℤ, Real.exp (-a*(x+((k+1:ℤ):ℝ))^2) := by
      apply tsum_congr
      intro k
      push_cast
      congr 3
      ring
    _ = _ := (Equiv.addRight (1:ℤ)).tsum_eq (fun k : ℤ => Real.exp (-a*(x+(k:ℝ))^2))

/-- Exact mass of the unnormalised periodisation: Tonelli/Bochner summation
is justified by the summable integrals of its nonnegative summands. -/
theorem unitGaussianSum_mass (a : ℝ) (ha : 0 < a) :
    (∫ x in (0:ℝ)..1, unitGaussianSum a x)=Real.sqrt (Real.pi/a) := by
  have hi := integrable_exp_neg_mul_sq ha
  have hs := hi.hasSum_intervalIntegral_comp_add_int
  have hsum : Summable (fun k : ℤ => ∫ x in Ioc (0:ℝ) 1,
      ‖Real.exp (-a*(x+(k:ℝ))^2)‖) := by
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le,
      intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hs.summable
  have ht := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc (0:ℝ) 1))
    (fun k : ℤ => (show Continuous (fun x : ℝ => Real.exp (-a*(x+(k:ℝ))^2)) by
      fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hsum
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  change (∫ x in Ioc (0:ℝ) 1, ∑' k : ℤ, Real.exp (-a*(x+(k:ℝ))^2))=_
  rw [← ht]
  have he := hs.tsum_eq
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)] at he
  rw [he, integral_gaussian]

/-- Gaussian variance ε, period L, normalized on one period. -/
def periodicGaussian (L ε x : ℝ) : ℝ :=
  (L * Real.sqrt (Real.pi / (L^2/(2*ε))))⁻¹ *
    unitGaussianSum (L^2/(2*ε)) (x/L)

theorem periodicGaussian_smooth (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ContDiff ℝ ∞ (periodicGaussian L ε) := by
  exact contDiff_const.mul ((unitGaussianSum_smooth _ (div_pos (sq_pos_of_pos hL)
    (by positivity))).comp (contDiff_id.div_const L))

theorem periodicGaussian_positive (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) (x : ℝ) :
    0 < periodicGaussian L ε x := by
  apply mul_pos
  · exact inv_pos.mpr (mul_pos hL (Real.sqrt_pos.mpr
      (div_pos Real.pi_pos (div_pos (sq_pos_of_pos hL) (by positivity)))))
  · exact unitGaussianSum_positive _ (div_pos (sq_pos_of_pos hL) (by positivity)) _

theorem periodicGaussian_periodic (L ε : ℝ) (hL : 0 < L) :
    Function.Periodic (periodicGaussian L ε) L := by
  intro x
  dsimp [periodicGaussian]
  rw [add_div, div_self hL.ne', unitGaussianSum_periodic (L^2/(2*ε)) (x/L)]

theorem periodicGaussian_mass (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    (∫ x in (0:ℝ)..L, periodicGaussian L ε x)=1 := by
  have ha : 0 < L^2/(2*ε) := div_pos (sq_pos_of_pos hL) (by positivity)
  have hm := unitGaussianSum_mass _ ha
  unfold periodicGaussian
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div
    (unitGaussianSum (L^2/(2*ε))) hL.ne']
  simp only [zero_div, div_self hL.ne', smul_eq_mul]
  rw [hm]
  exact inv_mul_cancel₀ (mul_ne_zero hL.ne' (Real.sqrt_ne_zero'.mpr
    (div_pos Real.pi_pos ha)))

theorem periodicGaussian_shift_mass (L ε c : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    (∫ x in Icc 0 L, periodicGaussian L ε (x-c))=1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  rw [intervalIntegral.integral_comp_sub_right]
  have hp := (periodicGaussian_periodic L ε hL).intervalIntegral_add_eq (-c) 0
  convert hp.trans (by simpa using periodicGaussian_mass L ε hL hε) using 1 <;> ring

/-- The normalisation above is exactly the Gaussian normalisation, not a
new smoothing kernel with an unspecified mass. -/
theorem periodicGaussian_normalisation (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) :
    L*Real.sqrt (Real.pi/(L^2/(2*ε)))=Real.sqrt (2*Real.pi*ε) := by
  have ha : 0 < L^2/(2*ε) := div_pos (sq_pos_of_pos hL) (by positivity)
  have hleft : (L*Real.sqrt (Real.pi/(L^2/(2*ε))))^2=2*Real.pi*ε := by
    rw [mul_pow, Real.sq_sqrt (div_pos Real.pi_pos ha).le]
    field_simp
  have hright := Real.sq_sqrt (show 0 ≤ 2*Real.pi*ε by positivity)
  have hnonneg : 0 ≤ L*Real.sqrt (Real.pi/(L^2/(2*ε))) := by positivity
  nlinarith [Real.sqrt_nonneg (2*Real.pi*ε)]

/-- Pointwise equality to the actual sum of translated Gaussian densities. -/
theorem periodicGaussian_eq_tsum_pdf (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) (x : ℝ) :
    periodicGaussian L ε x=
      ∑' k : ℤ, ProbabilityTheory.gaussianPDFReal 0 ⟨ε,he.le⟩ (x+(k:ℝ)*L) := by
  dsimp [periodicGaussian]
  rw [periodicGaussian_normalisation L ε hL he]
  change (Real.sqrt (2*Real.pi*ε))⁻¹*(∑' k : ℤ, Real.exp (-(L^2/(2*ε))*(x/L+(k:ℝ))^2))=_
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  change (Real.sqrt (2*Real.pi*ε))⁻¹*Real.exp (-(L^2/(2*ε))*(x/L+(k:ℝ))^2)=
    (Real.sqrt (2*Real.pi*ε))⁻¹*Real.exp (-((x+(k:ℝ)*L)-0)^2/(2*ε))
  simp only [sub_zero]
  congr 2
  field_simp
  <;> ring

end
end LSV
