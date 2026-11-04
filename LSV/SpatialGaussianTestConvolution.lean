import LSV.SpatialGaussianHeatEquation
import LSV.PeriodicTestSmoothing
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Spatial test transported by the actual two-dimensional Gaussian. -/
def spatialGaussianTest (A : ℝ) (φ : ℝ×ℝ→ℝ) : ℝ×ℝ→ℝ :=
  spatialGaussianKernel A ⋆[lsmul ℝ ℝ,volume] φ

theorem spatialGaussianTest_smooth (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (spatialGaussianTest A φ) :=
  hc.contDiff_convolution_right (lsmul ℝ ℝ)
    (spatialGaussianKernel_integrable_mass A hA).1.locallyIntegrable hφ

/-- Differentiation is transferred to the compact smooth test. -/
theorem spatialGaussianTest_fderiv_apply (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z e : ℝ×ℝ) :
    fderiv ℝ (spatialGaussianTest A φ) z e=
      spatialGaussianTest A (fun w=>fderiv ℝ φ w e) z := by
  have hk:=(spatialGaussianKernel_integrable_mass A hA).1.locallyIntegrable
  have hh:=(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hk (hφ.of_le (by simp)) z).fderiv
  change fderiv ℝ (spatialGaussianKernel A ⋆[lsmul ℝ ℝ,volume] φ) z e=_
  rw [hh]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hk (hc.fderiv ℝ)
    (hφ.continuous_fderiv (by simp)) z e

theorem spatialGaussianTest_partialX (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    partialX (spatialGaussianTest A φ)=spatialGaussianTest A (partialX φ) :=
  funext (fun z=>spatialGaussianTest_fderiv_apply A hA φ hφ hc z (1,0))

theorem spatialGaussianTest_partialY (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    partialY (spatialGaussianTest A φ)=spatialGaussianTest A (partialY φ) :=
  funext (fun z=>spatialGaussianTest_fderiv_apply A hA φ hφ hc z (0,1))

theorem spatialTestJet_compact (φ : ℝ×ℝ→ℝ) (hc : HasCompactSupport φ)
    (i : Fin 6) : HasCompactSupport (spatialTestJet φ i) := by
  fin_cases i
  · exact hc
  · exact hc.fderiv_apply ℝ (1,0)
  · exact hc.fderiv_apply ℝ (0,1)
  · exact (hc.fderiv_apply ℝ (1,0)).fderiv_apply ℝ (1,0)
  · exact (hc.fderiv_apply ℝ (1,0)).fderiv_apply ℝ (0,1)
  · exact (hc.fderiv_apply ℝ (0,1)).fderiv_apply ℝ (0,1)

theorem spatialGaussianTest_jet (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin 6) :
    spatialTestJet (spatialGaussianTest A φ) i=spatialGaussianTest A (spatialTestJet φ i) := by
  fin_cases i
  · rfl
  · exact spatialGaussianTest_partialX A hA φ hφ hc
  · exact spatialGaussianTest_partialY A hA φ hφ hc
  · change partialX (partialX (spatialGaussianTest A φ))=_
    rw [spatialGaussianTest_partialX A hA φ hφ hc]
    exact spatialGaussianTest_partialX A hA _ (smooth_partialX _ hφ) (hc.fderiv_apply ℝ (1,0))
  · change partialY (partialX (spatialGaussianTest A φ))=_
    rw [spatialGaussianTest_partialX A hA φ hφ hc]
    exact spatialGaussianTest_partialY A hA _ (smooth_partialX _ hφ) (hc.fderiv_apply ℝ (1,0))
  · change partialY (partialY (spatialGaussianTest A φ))=_
    rw [spatialGaussianTest_partialY A hA φ hφ hc]
    exact spatialGaussianTest_partialY A hA _ (smooth_partialY _ hφ) (hc.fderiv_apply ℝ (0,1))

theorem spatialGaussianTest_bound (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (B : ℝ) (hb : ∀z,|φ z|≤B) (z : ℝ×ℝ) :
    |spatialGaussianTest A φ z|≤B := by
  change |∫y,spatialGaussianKernel A y*φ (z-y) ∂volume|≤B
  have hh:=norm_integral_le_of_norm_le
    ((spatialGaussianKernel_integrable_mass A hA).1.mul_const B)
    (ae_of_all volume (fun y=>show ‖spatialGaussianKernel A y*φ (z-y)‖≤
      spatialGaussianKernel A y*B from by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (spatialGaussianKernel_positive A hA y).le,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb (z-y)) (spatialGaussianKernel_positive A hA y).le))
  simpa only [Real.norm_eq_abs,integral_mul_const,
    (spatialGaussianKernel_integrable_mass A hA).2,one_mul] using hh

end
end LSV
