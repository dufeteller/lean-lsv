import LSV.SpatialGaussianLawC1
import LSV.SpatialGaussianCompactLower

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

theorem spatial_quotient_fderiv_bound (f g : ℝ×ℝ→ℝ) (z : ℝ×ℝ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (c U V W : ℝ) (hc : 0<c) (hgc : c≤g z)
    (hU : ‖f z‖≤U) (hV : ‖fderiv ℝ f z‖≤V) (hW : ‖fderiv ℝ g z‖≤W) :
    ‖fderiv ℝ (fun x=>f x/g x) z‖≤U/c^2*W+V/c := by
  have hgp : 0<g z:=hc.trans_le hgc
  have hi:=((hasDerivAt_inv hgp.ne').comp_hasFDerivAt z hg.hasFDerivAt)
  have hh:=hf.hasFDerivAt.mul hi
  simp only [Function.comp_def] at hh
  have he : (fun x=>f x/g x)=f*(fun x=>(g x)⁻¹):=by funext x; exact div_eq_mul_inv _ _
  rw [he,hh.fderiv]
  have hinv : (g z)⁻¹≤c⁻¹:=by simpa only [one_div] using one_div_le_one_div_of_le hc hgc
  have hsq : c^2≤(g z)^2:=by nlinarith
  have hinv2 : ((g z)^2)⁻¹≤(c^2)⁻¹:=by
    simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hc) hsq
  have hU0 : 0≤U:=(norm_nonneg _).trans hU
  have hV0 : 0≤V:=(norm_nonneg _).trans hV
  have hW0 : 0≤W:=(norm_nonneg _).trans hW
  calc
    _≤‖f z • (-(g z^2)⁻¹ • fderiv ℝ g z)‖+
        ‖(g z)⁻¹ • fderiv ℝ f z‖:=norm_add_le _ _
    _=‖f z‖*(((g z)^2)⁻¹*‖fderiv ℝ g z‖)+(g z)⁻¹*‖fderiv ℝ f z‖:=by
      rw [norm_smul,norm_smul,norm_smul]
      simp only [Real.norm_eq_abs,abs_neg,abs_inv,abs_pow,abs_of_pos hgp]
    _≤U*((c^2)⁻¹*W)+c⁻¹*V:=by gcongr
    _=U/c^2*W+V/c:=by ring

/-- Values and true derivatives of the averaged coefficient are bounded
locally by its original L¹ norm. The lower density bound is an explicit
input here and is constructed uniformly from tightness by the next layer. -/
theorem spatialGaussianConditionalWeight_C1_bound
    (lo hi : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀ (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ),A∈Icc lo hi→
      ∀ f : ℝ×ℝ→ℝ,Measurable f→Integrable f (μ : Measure (ℝ×ℝ))→
      ∀c : ℝ,0<c→∀z,c≤spatialGaussianLawDensity μ A z→
      ‖spatialGaussianConditionalWeight μ A f z‖≤(B/c)*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))) ∧
      ‖fderiv ℝ (spatialGaussianConditionalWeight μ A f) z‖≤
        (B^2/c^2+B/c)*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawWeight_uniform_C1_bound lo hi hlo
  refine ⟨B,hB,?_⟩
  intro μ A hA f hfm hfi c hc z hz
  have hAp:=hlo.trans_le hA.1
  have hN:=hb μ A hA f hfm hfi z
  have hD:=hb μ A hA (fun _=>1) measurable_const (integrable_const 1) z
  simp only [norm_one,integral_const,probReal_univ,smul_eq_mul,mul_one] at hD
  constructor
  · change ‖spatialGaussianLawWeight μ A f z/spatialGaussianLawDensity μ A z‖≤_
    rw [norm_div,Real.norm_of_nonneg (spatialGaussianLawDensity_positive μ A hAp z).le]
    calc
      _≤(B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))))/c:=by
        exact (div_le_div_of_nonneg_right hN.1 (spatialGaussianLawDensity_positive μ A hAp z).le).trans
          (div_le_div_of_nonneg_left ((norm_nonneg _).trans hN.1) hc hz)
      _=_:=by ring
  · have hh:=spatial_quotient_fderiv_bound
      (spatialGaussianLawWeight μ A f) (spatialGaussianLawDensity μ A) z
      ((spatialGaussianLawWeight_contDiff_one μ A hAp f hfm hfi).differentiable (by norm_num)).differentiableAt
      ((spatialGaussianLawDensity_contDiff_one μ A hAp).differentiable (by norm_num)).differentiableAt
      c (B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ)))) (B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ)))) B
      hc hz hN.1 hN.2 hD.2
    exact hh.trans_eq (by ring)

end
end LSV
