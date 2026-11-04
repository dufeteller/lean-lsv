import LSV.SpatialGaussianTestConvolution

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Convolution against a compact spatial test, also for signed kernels. -/
def spatialKernelTest (K φ : ℝ×ℝ→ℝ) : ℝ×ℝ→ℝ := K ⋆[lsmul ℝ ℝ,volume] φ

theorem spatialKernelTest_smooth (K φ : ℝ×ℝ→ℝ) (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (spatialKernelTest K φ) :=
  hc.contDiff_convolution_right (lsmul ℝ ℝ) hK hφ

theorem spatialKernelTest_fderiv_apply (K φ : ℝ×ℝ→ℝ) (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z e : ℝ×ℝ) :
    fderiv ℝ (spatialKernelTest K φ) z e=spatialKernelTest K (fun w=>fderiv ℝ φ w e) z := by
  change fderiv ℝ (K ⋆[lsmul ℝ ℝ,volume] φ) z e=_
  rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hK (hφ.of_le (by simp)) z).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hK (hc.fderiv ℝ)
    (hφ.continuous_fderiv (by simp)) z e

theorem spatialKernelTest_partialX (K φ : ℝ×ℝ→ℝ) (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    partialX (spatialKernelTest K φ)=spatialKernelTest K (partialX φ) :=
  funext (fun z=>spatialKernelTest_fderiv_apply K φ hK hφ hc z (1,0))

theorem spatialKernelTest_partialY (K φ : ℝ×ℝ→ℝ) (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    partialY (spatialKernelTest K φ)=spatialKernelTest K (partialY φ) :=
  funext (fun z=>spatialKernelTest_fderiv_apply K φ hK hφ hc z (0,1))

theorem spatialKernelTest_jet (K φ : ℝ×ℝ→ℝ) (hK : LocallyIntegrable K volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 6) :
    spatialTestJet (spatialKernelTest K φ) i=spatialKernelTest K (spatialTestJet φ i) := by
  fin_cases i
  · rfl
  · exact spatialKernelTest_partialX K φ hK hφ hc
  · exact spatialKernelTest_partialY K φ hK hφ hc
  · change partialX (partialX (spatialKernelTest K φ))=_
    rw [spatialKernelTest_partialX K φ hK hφ hc]
    exact spatialKernelTest_partialX K _ hK (smooth_partialX _ hφ) (hc.fderiv_apply ℝ (1,0))
  · change partialY (partialX (spatialKernelTest K φ))=_
    rw [spatialKernelTest_partialX K φ hK hφ hc]
    exact spatialKernelTest_partialY K _ hK (smooth_partialX _ hφ) (hc.fderiv_apply ℝ (1,0))
  · change partialY (partialY (spatialKernelTest K φ))=_
    rw [spatialKernelTest_partialY K φ hK hφ hc]
    exact spatialKernelTest_partialY K _ hK (smooth_partialY _ hφ) (hc.fderiv_apply ℝ (0,1))

theorem spatialKernelTest_bound (K φ : ℝ×ℝ→ℝ) (hi : Integrable φ volume)
    (B : ℝ) (hb : ∀z,‖K z‖≤B) (z : ℝ×ℝ) :
    |spatialKernelTest K φ z|≤B*(∫y,‖φ y‖ ∂volume) := by
  have hh:=norm_integral_le_of_norm_le ((hi.norm.comp_sub_left z).const_mul B)
    (ae_of_all volume (fun y=>show ‖K y*φ (z-y)‖≤B*‖φ (z-y)‖ from by
      rw [norm_mul];exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)))
  rw [integral_const_mul,integral_sub_left_eq_self (fun y : ℝ×ℝ=>‖φ y‖) volume z] at hh
  exact hh

theorem spatialKernelTest_parameter_measurable (K : ℝ×(ℝ×ℝ)→ℝ) (hK : Measurable K)
    (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialKernelTest (fun y=>K (w.1,y)) φ w.2) := by
  have hm : Measurable (fun w : (ℝ×(ℝ×ℝ))×(ℝ×ℝ)=>K (w.1.1,w.2)*φ (w.1.2-w.2)):=
    (hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hφ.comp (measurable_fst.snd.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end
end LSV
