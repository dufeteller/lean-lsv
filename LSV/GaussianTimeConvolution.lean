import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The normalized fractional time kernel. At positive times its order
one half is the weak singularity occurring in Gaussian parametrices. -/
def gaussianTimeKernel (α t : ℝ) : ℝ := t^(α-1)/Real.Gamma α

theorem gaussianTimeKernel_pos (α t : ℝ) (hα : 0<α) (ht : 0<t) :
    0<gaussianTimeKernel α t :=
  div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hα)

/-- Real beta integral on an arbitrary positive interval, obtained from
the verified complex beta/gamma identity. -/
theorem gaussianTime_beta_integral
    (α β t : ℝ) (hα : 0<α) (hβ : 0<β) (ht : 0<t) :
    (∫ u in 0..t,u^(α-1)*(t-u)^(β-1))=
      t^(α+β-1)*(Real.Gamma α*Real.Gamma β/Real.Gamma (α+β)) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have he : (∫ u in 0..t,((u^(α-1)*(t-u)^(β-1):ℝ):ℂ))=
      ∫ u in 0..t,(u:ℂ)^((α:ℂ)-1)*((t:ℂ)-u)^((β:ℂ)-1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.le] at hu
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hu.1,
      Complex.ofReal_cpow (sub_nonneg.mpr hu.2)]
    push_cast
    rfl
  rw [he,Complex.betaIntegral_scaled (α:ℂ) (β:ℂ) ht,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hα) (by simpa using hβ)]
  rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.le]
  push_cast
  rw [← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal]

/-- The beta singularities are integrable, including when both exponents
are negative. Splitting at half time treats each endpoint separately. -/
theorem gaussianTime_beta_intervalIntegrable
    (α β t : ℝ) (hα : 0<α) (hβ : 0<β) (ht : 0<t) :
    IntervalIntegrable (fun u=>u^(α-1)*(t-u)^(β-1)) volume 0 t := by
  have hleft (α β : ℝ) (hα : 0<α) :
      IntervalIntegrable (fun u=>u^(α-1)*(t-u)^(β-1)) volume 0 (t/2) := by
    apply IntervalIntegrable.mul_continuousOn
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<α-1))
    apply continuousOn_of_forall_continuousAt
    intro u hu
    rw [uIcc_of_le (by positivity : (0:ℝ)≤t/2)] at hu
    apply ContinuousAt.rpow (by fun_prop) continuousAt_const
    left
    linarith [hu.2]
  refine (hleft α β hα).trans ?_
  rw [IntervalIntegrable.iff_comp_neg]
  convert ((hleft β α hβ).comp_add_right t).symm using 1
  · ext u
    have he : t-(u+t) = -u := by ring
    rw [he]
    simp only [sub_neg_eq_add,add_comm,mul_comm]
  · ring
  · ring

/-- Exact convolution law for normalized time kernels. It produces the
Gamma denominators needed to control all iterations, rather than assuming
an iterative bound. -/
theorem gaussianTimeKernel_convolution
    (α β t : ℝ) (hα : 0<α) (hβ : 0<β) (ht : 0<t) :
    IntervalIntegrable (fun u=>gaussianTimeKernel α u*gaussianTimeKernel β (t-u)) volume 0 t ∧
    (∫ u in 0..t,gaussianTimeKernel α u*gaussianTimeKernel β (t-u))=
      gaussianTimeKernel (α+β) t := by
  have hΓα : Real.Gamma α≠0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hΓβ : Real.Gamma β≠0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  unfold gaussianTimeKernel
  simp_rw [div_mul_div_comm]
  refine ⟨(gaussianTime_beta_intervalIntegrable α β t hα hβ ht).div_const _,?_⟩
  rw [intervalIntegral.integral_div,gaussianTime_beta_integral α β t hα hβ ht]
  field_simp


@[simp] theorem gaussianTimeKernel_one (t : ℝ) : gaussianTimeKernel 1 t=1 := by
  simp only [gaussianTimeKernel,sub_self,Real.rpow_zero,Real.Gamma_one,div_one]

/-- Explicit normalization of the half-order singularity. -/
theorem gaussianTimeKernel_half (t : ℝ) :
    gaussianTimeKernel (1/2) t=t^(-(1:ℝ)/2)/Real.sqrt Real.pi := by
  rw [gaussianTimeKernel,Real.Gamma_one_half_eq]
  congr 2
  norm_num

/-- Integrating the singular time kernel raises its order by one. -/
theorem gaussianTimeKernel_integral (α t : ℝ) (hα : 0<α) (ht : 0<t) :
    IntervalIntegrable (gaussianTimeKernel α) volume 0 t ∧
      (∫ u in 0..t,gaussianTimeKernel α u)=gaussianTimeKernel (α+1) t := by
  simpa only [gaussianTimeKernel_one,mul_one] using
    gaussianTimeKernel_convolution α 1 t hα zero_lt_one ht

end
end LSV
