import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Centred Gaussian heat kernel of variance t. Only positive times are
used in its convolution identities. -/
def gaussianHeatKernel (t x : ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi*t))⁻¹*Real.exp (-(x^2)/(2*t))

theorem gaussianHeatKernel_eq_pdf (t x : ℝ) (ht : 0≤t) :
    gaussianHeatKernel t x=gaussianPDFReal 0 t.toNNReal x := by
  simp only [gaussianHeatKernel,gaussianPDFReal,Real.coe_toNNReal _ ht,sub_zero]

theorem gaussianHeatKernel_pos (t x : ℝ) (ht : 0<t) : 0<gaussianHeatKernel t x := by
  unfold gaussianHeatKernel
  positivity

theorem gaussianHeatKernel_integrable (t : ℝ) (ht : 0<t) : Integrable (gaussianHeatKernel t) := by
  have he : gaussianHeatKernel t=gaussianPDFReal 0 t.toNNReal := funext (fun x=>gaussianHeatKernel_eq_pdf t x ht.le)
  rw [he]
  exact integrable_gaussianPDFReal 0 t.toNNReal

theorem gaussianHeatKernel_integral (t : ℝ) (ht : 0<t) : (∫ x,gaussianHeatKernel t x)=1 := by
  simp_rw [gaussianHeatKernel_eq_pdf t _ ht.le]
  exact integral_gaussianPDFReal_eq_one 0 (by simpa only [ne_eq,Real.toNNReal_eq_zero] using not_le.mpr ht)

/-- Completing the square gives a pointwise identity for two Gaussian
kernels. Its second factor is a translated probability density. -/
theorem gaussianHeatKernel_product
    (s t x z : ℝ) (hs : 0<s) (ht : 0<t) :
    gaussianHeatKernel s (x-z)*gaussianHeatKernel t z=
      gaussianHeatKernel (s+t) x*
        gaussianHeatKernel (s*t/(s+t)) (z-t*x/(s+t)) := by
  have hst : s+t≠0 := ne_of_gt (add_pos hs ht)
  have hs0 : s≠0 := ne_of_gt hs
  have ht0 : t≠0 := ne_of_gt ht
  have hc : 0<s*t/(s+t) := div_pos (mul_pos hs ht) (add_pos hs ht)
  have hn : Real.sqrt (2*Real.pi*s)*Real.sqrt (2*Real.pi*t)=
      Real.sqrt (2*Real.pi*(s+t))*Real.sqrt (2*Real.pi*(s*t/(s+t))) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have he : -((x-z)^2)/(2*s)+-(z^2)/(2*t)=
      -(x^2)/(2*(s+t))+-((z-t*x/(s+t))^2)/(2*(s*t/(s+t))) := by
    field_simp
    <;> ring
  unfold gaussianHeatKernel
  rw [mul_mul_mul_comm,mul_mul_mul_comm
    ((Real.sqrt (2*Real.pi*(s+t)))⁻¹) _]
  rw [← Real.exp_add,← Real.exp_add,he,← mul_inv,← mul_inv,hn]

/-- Spatial convolution of Gaussian majorants has exactly the summed
variance; no unknown convolution constant is assumed. -/
theorem gaussianHeatKernel_convolution
    (s t x : ℝ) (hs : 0<s) (ht : 0<t) :
    Integrable (fun z=>gaussianHeatKernel s (x-z)*gaussianHeatKernel t z) ∧
    (∫ z,gaussianHeatKernel s (x-z)*gaussianHeatKernel t z)=gaussianHeatKernel (s+t) x := by
  have hc : 0<s*t/(s+t) := div_pos (mul_pos hs ht) (add_pos hs ht)
  have hi := (gaussianHeatKernel_integrable _ hc).comp_sub_right (t*x/(s+t))
  simp_rw [gaussianHeatKernel_product s t x _ hs ht]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self,gaussianHeatKernel_integral _ hc,mul_one]


/-- The majorant kernel is precisely a Gaussian density centred at y. -/
theorem gaussianHeatKernel_sub_eq_pdf (t x y : ℝ) (ht : 0≤t) :
    gaussianHeatKernel t (x-y)=gaussianPDFReal y t.toNNReal x := by
  rw [gaussianHeatKernel_eq_pdf t (x-y) ht,gaussianPDFReal_sub,zero_add]

/-- The spatial convolution formula at arbitrary endpoints. -/
theorem gaussianHeatKernel_shifted_convolution
    (s t x y : ℝ) (hs : 0<s) (ht : 0<t) :
    Integrable (fun z=>gaussianHeatKernel s (x-z)*gaussianHeatKernel t (z-y)) ∧
    (∫ z,gaussianHeatKernel s (x-z)*gaussianHeatKernel t (z-y))=gaussianHeatKernel (s+t) (x-y) := by
  have h := gaussianHeatKernel_convolution s t (x-y) hs ht
  have he : (fun z=>gaussianHeatKernel s (x-z)*gaussianHeatKernel t (z-y))=
      (fun z=>gaussianHeatKernel s ((x-y)-(z-y))*gaussianHeatKernel t (z-y)) := by
    funext z
    rw [show (x-y)-(z-y)=x-z by ring]
  rw [he]
  refine ⟨h.1.comp_sub_right y,?_⟩
  rw [integral_sub_right_eq_self (fun z=>gaussianHeatKernel s ((x-y)-z)*gaussianHeatKernel t z) y]
  exact h.2

end
end LSV
