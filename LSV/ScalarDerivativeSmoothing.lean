import LSV.ScalarWeakConvolution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem compactTimeMeasure_eq_active (T : ℝ) : compactTimeMeasure T=activeTimeMeasure T :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

namespace ScalarPeriodicKernel
variable {L : ℝ}

theorem densityConvolution_integrable (K : ScalarPeriodicKernel L) (hL : 0<L)
    (f : ℝ → ℝ) (hi : Integrable f (volume.restrict (Icc 0 L))) (x : ℝ) :
    Integrable (fun y => f y*K.value (x-y)) (volume.restrict (Icc 0 L)) := by
  obtain ⟨C,_,hC⟩ := K.bounded hL
  exact hi.mul_bdd (K.smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hC (x-y)))

theorem densityConvolution_add (K : ScalarPeriodicKernel L) (hL : 0<L)
    (f g : ℝ → ℝ) (hf : Integrable f (volume.restrict (Icc 0 L)))
    (hg : Integrable g (volume.restrict (Icc 0 L))) (x : ℝ) :
    K.densityConvolution (fun y => f y+g y) x=K.densityConvolution f x+K.densityConvolution g x := by
  simp only [densityConvolution,add_mul]
  exact integral_add (K.densityConvolution_integrable hL f hf x)
    (K.densityConvolution_integrable hL g hg x)

theorem densityConvolution_const_mul (K : ScalarPeriodicKernel L) (c : ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    K.densityConvolution (fun y => c*f y) x=c*K.densityConvolution f x := by
  simp only [densityConvolution,mul_assoc,integral_const_mul]

end ScalarPeriodicKernel

namespace SmoothPeriodicScalarInput

theorem smoothedDensity_derivative_weak (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedDensity K.derivative t x=K.densityConvolution (fun y => Q (t,y)) x := by
  have hw := scalar_weak_convolution d.T d.L d.hL d.weakDensity Q hQ K
  rw [← compactTimeMeasure_eq_active] at hw
  filter_upwards [hw,d.smoothedDensity_occupation_sections K.derivative] with t ht hs
  filter_upwards [hs] with x hx
  exact hx.trans (ht x).symm

theorem smoothedFlux_derivative_weak (d : SmoothPeriodicScalarInput)
    (R : ℝ × ℝ → ℝ)
    (hR : HasScalarPeriodicWeakDerivative d.T d.L (fun tx => d.a tx*d.weakDensity tx) R)
    (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedFlux K.derivative t x=K.densityConvolution (fun y => R (t,y)) x := by
  have hw := scalar_weak_convolution d.T d.L d.hL _ R hR K
  rw [← compactTimeMeasure_eq_active] at hw
  filter_upwards [hw,d.smoothedFlux_occupation_sections K.derivative] with t ht hs
  filter_upwards [hs] with x hx
  exact hx.trans (ht x).symm

/-- Exact convolution identity for the first-order error after differentiating
the scalar equation once. It uses only the genuine weak derivative Q of q.
The remaining lower-order source contains q and Q, not a second derivative. -/
theorem differentiated_error_convolution (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedFirstOrderError K.derivative t x=
        K.derivative.densityConvolution (fun y => d.a (t,y)*Q (t,y)) x-
        d.a (t,x)*K.derivative.densityConvolution (fun y => Q (t,y)) x+
        K.densityConvolution (fun y => d.a (t,y)*Q (t,y)) x+
        K.densityConvolution (fun y => partialY d.a (t,y)*Q (t,y)+
          (partialY (partialY d.a) (t,y)+partialY d.a (t,y))*d.weakDensity (t,y)) x := by
  let R := fun tx => d.a tx*Q tx+partialY d.a tx*d.weakDensity tx
  let G := fun tx => partialY d.a tx*Q tx+partialY (partialY d.a) tx*d.weakDensity tx
  have hR := scalar_periodic_weak_product d.T d.L _ Q d.a hQ d.smooth_a d.periodic_a
  have hG := scalar_periodic_weak_product d.T d.L _ Q (partialY d.a) hQ
    (smooth_partialY d.a d.smooth_a) (partialY_spatial_periodic d.a d.smooth_a d.L d.periodic_a)
  have hconv := scalar_weak_convolution d.T d.L d.hL _ G hG K
  rw [← compactTimeMeasure_eq_active] at hconv
  have haQ : Integrable (fun tx => d.a tx*Q tx) d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]
    simpa only [mul_comm] using scalar_periodic_product_integrable d.T d.L Q d.a hQ.2.1 d.smooth_a.continuous
  have haxq : Integrable (fun tx => partialY d.a tx*d.weakDensity tx) d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]
    exact hG.1
  have hGi : Integrable G d.scalarOccupationBase := by rw [d.scalarOccupationBase_eq_active]; exact hG.2.1
  filter_upwards [d.smoothedFlux_derivative_weak R hR K.derivative,
    d.smoothedFlux_derivative_weak R hR K,d.smoothedDensity_derivative_weak Q hQ K.derivative,
    hconv,haQ.prod_right_ae,haxq.prod_right_ae,hGi.prod_right_ae] with t hA2 hA1 hq2 hcv hai haxi hgi
  filter_upwards [hA2,hA1,hq2] with x hx2 hx1 hqx
  have hs (J : ScalarPeriodicKernel d.L) : J.densityConvolution (fun y => R (t,y)) x=
      J.densityConvolution (fun y => d.a (t,y)*Q (t,y)) x+
        J.densityConvolution (fun y => partialY d.a (t,y)*d.weakDensity (t,y)) x :=
    J.densityConvolution_add d.hL _ _ hai haxi x
  have hlow : K.densityConvolution (fun y => partialY d.a (t,y)*Q (t,y)+
      (partialY (partialY d.a) (t,y)+partialY d.a (t,y))*d.weakDensity (t,y)) x=
      K.densityConvolution (fun y => G (t,y)) x+
        K.densityConvolution (fun y => partialY d.a (t,y)*d.weakDensity (t,y)) x := by
    rw [← K.densityConvolution_add d.hL _ _ hgi haxi x]
    unfold ScalarPeriodicKernel.densityConvolution
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by dsimp [G]; ring)
  unfold smoothedFirstOrderError
  rw [hx2,hx1,hqx,hs K.derivative,hs K,← hcv x,hlow]
  ring

end SmoothPeriodicScalarInput
end
end LSV
