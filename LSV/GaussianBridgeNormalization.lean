import LSV.GaussianSignedKernelConvolution
import LSV.ScalarGaussianTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def gaussianBridgeVariance (c u v : ℝ) : ℝ := c*u*v/(u+v)

def gaussianBridgeMean (u v x y : ℝ) : ℝ := y+v/(u+v)*(x-y)

theorem gaussianBridgeVariance_pos (c u v : ℝ) (hc : 0<c) (hu : 0<u) (hv : 0<v) :
    0<gaussianBridgeVariance c u v := by unfold gaussianBridgeVariance;positivity

/-- Standardizing a positive-variance heat kernel includes the exact Jacobian. -/
theorem gaussianHeatKernel_standardize (V w : ℝ) (hV : 0<V) :
    Real.sqrt V*gaussianHeatKernel V (Real.sqrt V*w)=gaussianHeatKernel 1 w := by
  have hs := Real.sqrt_pos.mpr hV
  have hn : Real.sqrt (2*Real.pi*V)=Real.sqrt (2*Real.pi)*Real.sqrt V :=
    Real.sqrt_mul (by positivity) V
  have he : -((Real.sqrt V*w)^2)/(2*V)=-(w^2)/2 := by
    rw [mul_pow,Real.sq_sqrt hV.le]
    field_simp
  unfold gaussianHeatKernel
  rw [hn,he]
  simp only [mul_one]
  field_simp

/-- The Gaussian bridge removes the endpoint-dependent center and the singular
variance from the integration variable. This gives an integrable fixed Gaussian
majorant even as an intermediate time approaches either endpoint. -/
theorem gaussianBridge_transformed_product (c u v x y w : ℝ)
    (hc : 0<c) (hu : 0<u) (hv : 0<v) :
    let V:=gaussianBridgeVariance c u v
    let z:=gaussianBridgeMean u v x y+Real.sqrt V*w
    Real.sqrt V*(gaussianHeatKernel (c*u) (x-z)*gaussianHeatKernel (c*v) (z-y))=
      gaussianHeatKernel (c*(u+v)) (x-y)*gaussianHeatKernel 1 w := by
  dsimp only
  let V:=gaussianBridgeVariance c u v
  let z:=gaussianBridgeMean u v x y+Real.sqrt V*w
  have hV : 0<V := gaussianBridgeVariance_pos c u v hc hu hv
  have hvform : (c*u)*(c*v)/(c*u+c*v)=V := by
    dsimp [V,gaussianBridgeVariance]
    have he : c*u+c*v=c*(u+v) := by ring
    rw [he]
    field_simp
  have hmform : (c*v)*(x-y)/(c*u+c*v)=v/(u+v)*(x-y) := by
    rw [show c*u+c*v=c*(u+v) by ring]
    field_simp
  have hzform : z-y-v/(u+v)*(x-y)=Real.sqrt V*w := by dsimp [z,gaussianBridgeMean];ring
  have hh := gaussianHeatKernel_product (c*u) (c*v) (x-y) (z-y) (mul_pos hc hu) (mul_pos hc hv)
  rw [show (x-y)-(z-y)=x-z by ring,hvform,hmform,hzform,
    show c*u+c*v=c*(u+v) by ring] at hh
  change Real.sqrt V*(gaussianHeatKernel (c*u) (x-z)*gaussianHeatKernel (c*v) (z-y))=_
  rw [hh,← mul_assoc,mul_comm (Real.sqrt V),mul_assoc,gaussianHeatKernel_standardize V w hV]

/-- Exact affine change of variable for the total Bochner integral. The
nonzero Jacobian is proved, not assumed through an integrability convention. -/
theorem integral_gaussianBridge_standardize (f : ℝ→ℝ) (m V : ℝ) (hV : 0<V) :
    (∫ w,Real.sqrt V*f (m+Real.sqrt V*w))=∫ z,f z := by
  have hs := Real.sqrt_pos.mpr hV
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun z=>f (m+z)) (Real.sqrt V),
    integral_add_left_eq_self f m,smul_eq_mul,abs_of_pos (inv_pos.mpr hs)]
  field_simp

end
end LSV
