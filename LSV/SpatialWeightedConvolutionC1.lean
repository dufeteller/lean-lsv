import LSV.SpatialGaussianLawSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

def spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  ∫y,K (z-y)*f y ∂μ

def spatialWeightedConvolutionDerivative (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ)
    (z : ℝ×ℝ) : (ℝ×ℝ)→L[ℝ]ℝ :=
  ∫y,f y • fderiv ℝ K (z-y) ∂μ

theorem spatialWeightedConvolution_hasFDerivAt
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁)
    (z : ℝ×ℝ) : HasFDerivAt (spatialWeightedConvolution μ K f)
      (spatialWeightedConvolutionDerivative μ K f z) z := by
  have hdc : Continuous (fderiv ℝ K):=hK.continuous_fderiv (by norm_num)
  have hi : Integrable (fun y=>K (z-y)*f y) μ:=by
    apply hfi.bdd_mul (hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    exact ae_of_all _ (fun y=>hb₀ (z-y))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun z y=>K (z-y)*f y) (F':=fun z y=>f y • fderiv ℝ K (z-y))
    (bound:=fun y=>B₁*‖f y‖) (s:=univ) (x₀:=z) univ_mem
    (Eventually.of_forall (fun x=>((hK.continuous.comp
      (continuous_const.sub continuous_id)).measurable.mul hfm).aestronglyMeasurable)) hi
    ((hfm.smul (hdc.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (ae_of_all _ (fun y x _=>by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hb₁ (x-y)) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    (hfi.norm.const_mul B₁)
  exact ae_of_all _ (fun y x _=>by
    have hh:=(((hK.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub_const y)).mul_const (f y)
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hh)

theorem spatialWeightedConvolutionDerivative_continuous
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B : ℝ) (hb : ∀z,‖fderiv ℝ K z‖≤B) :
    Continuous (spatialWeightedConvolutionDerivative μ K f) := by
  have hdc : Continuous (fderiv ℝ K):=hK.continuous_fderiv (by norm_num)
  apply continuous_of_dominated (bound:=fun y=>B*‖f y‖)
  · intro z
    exact ((hfm.smul (hdc.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
  · intro z
    exact ae_of_all _ (fun y=>by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hb (z-y)) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · exact hfi.norm.const_mul B
  · exact ae_of_all _ (fun y=>(hdc.comp (continuous_id.sub continuous_const)).const_smul (f y))

/-- Genuine C¹ regularity of an integral against a possibly singular law;
only L¹ of the original coefficient is required. -/
theorem spatialWeightedConvolution_contDiff_one
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁) :
    ContDiff ℝ 1 (spatialWeightedConvolution μ K f) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨spatialWeightedConvolutionDerivative μ K f,
    spatialWeightedConvolutionDerivative_continuous μ K f hK hfm hfi B₁ hb₁,
    spatialWeightedConvolution_hasFDerivAt μ K f hK hfm hfi B₀ B₁ hb₀ hb₁⟩

theorem spatialWeightedConvolution_fderiv_bound
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁)
    (z : ℝ×ℝ) :
    ‖fderiv ℝ (spatialWeightedConvolution μ K f) z‖≤B₁*(∫y,‖f y‖ ∂μ) := by
  rw [(spatialWeightedConvolution_hasFDerivAt μ K f hK hfm hfi B₀ B₁ hb₀ hb₁ z).fderiv]
  have hh:=norm_integral_le_of_norm_le (hfi.norm.const_mul B₁)
    (ae_of_all μ (fun y=>show ‖f y • fderiv ℝ K (z-y)‖≤B₁*‖f y‖ from by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hb₁ (z-y)) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  simpa only [spatialWeightedConvolutionDerivative,integral_const_mul] using hh

end
end LSV
