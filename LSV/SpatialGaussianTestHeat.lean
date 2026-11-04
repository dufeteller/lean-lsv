import LSV.SpatialGaussianACTest
import LSV.WeakInverseQuotient

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- Integration by parts transfers a derivative of a noncompact smooth
kernel to the compact test. No integrability of the kernel at infinity
is required, since the translated test is compactly supported. -/
theorem spatialKernelTest_derivative_transfer (K φ : ℝ×ℝ→ℝ)
    (hK : ContDiff ℝ ∞ K) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (e z : ℝ×ℝ) :
    spatialKernelTest (fun y=>fderiv ℝ K y e) φ z=
      spatialKernelTest K (fun y=>fderiv ℝ φ y e) z := by
  let ψ:=fun y : ℝ×ℝ=>φ (z-y)
  have hψ : ContDiff ℝ ∞ ψ:=hφ.comp (contDiff_const.sub contDiff_id)
  let E : (ℝ×ℝ)≃ₜ(ℝ×ℝ) := {
    toFun:=fun y=>z-y
    invFun:=fun y=>z-y
    left_inv:=fun y=>by simp
    right_inv:=fun y=>by simp
    continuous_toFun:=continuous_const.sub continuous_id
    continuous_invFun:=continuous_const.sub continuous_id }
  have hψc : HasCompactSupport ψ:=hc.comp_homeomorph E
  have hd (y : ℝ×ℝ) : fderiv ℝ ψ y e= -fderiv ℝ φ (z-y) e := by
    have hh:=((hφ.differentiable (by simp) (z-y)).hasFDerivAt).comp y
      ((hasFDerivAt_const z y).sub (hasFDerivAt_id y))
    change fderiv ℝ (φ ∘ HSub.hSub z) y e=_
    rw [hh.fderiv]
    simp
  have hkd : Continuous (fun y=>fderiv ℝ K y e):=
    ((hK.fderiv_right (show (∞:ℕ∞ω)+1≤∞ by simp)).clm_apply contDiff_const).continuous
  have hh:=differentiable_weak_identity K (hK.differentiable (by simp)) e hkd ⟨ψ,hψ,hψc⟩
  change (∫y,fderiv ℝ K y e*φ (z-y))= -(∫y,K y*fderiv ℝ ψ y e) at hh
  simp_rw [hd,mul_neg,integral_neg,neg_neg] at hh
  exact hh

theorem spatialKernelTest_second_derivative_transfer (K φ : ℝ×ℝ→ℝ)
    (hK : ContDiff ℝ ∞ K) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (e z : ℝ×ℝ) :
    spatialKernelTest (fun y=>fderiv ℝ (fun w=>fderiv ℝ K w e) y e) φ z=
      spatialKernelTest K (fun y=>fderiv ℝ (fun w=>fderiv ℝ φ w e) y e) z := by
  rw [spatialKernelTest_derivative_transfer _ φ
    ((hK.fderiv_right (by simp)).clm_apply contDiff_const) hφ hc e z]
  exact spatialKernelTest_derivative_transfer K _ hK
    ((hφ.fderiv_right (by simp)).clm_apply contDiff_const) (hc.fderiv_apply ℝ e) e z

/-- The proved variance rate is exactly one half of the convolution of
the spatial Laplacian of the test, by two genuine integrations by parts. -/
theorem spatialGaussianVarianceRate_test (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : ℝ×ℝ) :
    spatialKernelTest (spatialGaussianVarianceRate A) φ z=
      (spatialGaussianTest A (partialX (partialX φ)) z+
        spatialGaussianTest A (partialY (partialY φ)) z)/2 := by
  have hK:=spatialGaussianKernel_contDiff A
  have hiX:=hc.convolutionExists_right (μ:=volume) (lsmul ℝ ℝ)
    (smooth_partialX _ (smooth_partialX _ hK)).continuous.locallyIntegrable hφ.continuous z
  have hiY:=hc.convolutionExists_right (μ:=volume) (lsmul ℝ ℝ)
    (smooth_partialY _ (smooth_partialY _ hK)).continuous.locallyIntegrable hφ.continuous z
  change Integrable (fun y => partialX (partialX (spatialGaussianKernel A)) y * φ (z-y)) volume at hiX
  change Integrable (fun y => partialY (partialY (spatialGaussianKernel A)) y * φ (z-y)) volume at hiY
  rw [spatialGaussianVarianceRate_eq A hA]
  change (∫y,((partialX (partialX (spatialGaussianKernel A)) y+
    partialY (partialY (spatialGaussianKernel A)) y)/2)*φ (z-y))=_
  simp_rw [add_div,add_mul,div_mul_eq_mul_div]
  rw [integral_add (hiX.div_const 2) (hiY.div_const 2),integral_div,integral_div]
  have hx:=spatialKernelTest_second_derivative_transfer (spatialGaussianKernel A) φ hK hφ hc (1,0) z
  have hy:=spatialKernelTest_second_derivative_transfer (spatialGaussianKernel A) φ hK hφ hc (0,1) z
  change spatialKernelTest (partialX (partialX (spatialGaussianKernel A))) φ z = spatialKernelTest (spatialGaussianKernel A) (partialX (partialX φ)) z at hx
  change spatialKernelTest (partialY (partialY (spatialGaussianKernel A))) φ z = spatialKernelTest (spatialGaussianKernel A) (partialY (partialY φ)) z at hy
  change spatialKernelTest (partialX (partialX (spatialGaussianKernel A))) φ z/2+
    spatialKernelTest (partialY (partialY (spatialGaussianKernel A))) φ z/2=_
  rw [hx,hy]
  change spatialGaussianTest A (partialX (partialX φ)) z/2+
    spatialGaussianTest A (partialY (partialY φ)) z/2=_
  ring

theorem spatialGaussianTimeRate_heat (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (t : ℝ) (ht : 0≤t) (z : ℝ×ℝ) :
    spatialGaussianTimeRate ε φ (t,z)=
      ε/2*(spatialGaussianTest (ε*(1+t)) (partialX (partialX φ)) z+
        spatialGaussianTest (ε*(1+t)) (partialY (partialY φ)) z) := by
  change (∫y,(ε*spatialGaussianVarianceRate (ε*(1+t)) y)*φ (z-y))=_
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  change ε*spatialKernelTest (spatialGaussianVarianceRate (ε*(1+t))) φ z=_
  rw [spatialGaussianVarianceRate_test _ (by positivity) φ hφ hc z]
  ring

end
end LSV
