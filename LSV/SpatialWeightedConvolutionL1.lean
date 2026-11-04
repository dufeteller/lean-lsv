import LSV.SpatialWeightedConvolutionC1
import LSV.SpatialGaussianOccupationL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Signed-kernel convolution of an integrable coefficient-law measure
is L1, with the actual kernel L1 norm. Positivity of the kernel is not
required, so this applies to its real derivatives. -/
theorem spatialWeightedConvolution_integrable_norm_le
    (μ : Measure (ℝ×ℝ)) [SFinite μ] (K f : ℝ×ℝ→ℝ)
    (hKm : Measurable K) (hKi : Integrable K volume)
    (hfm : Measurable f) (hfi : Integrable f μ) :
    Integrable (spatialWeightedConvolution μ K f) volume ∧
      (∫z,‖spatialWeightedConvolution μ K f z‖)≤
        (∫z,‖K z‖)*(∫y,‖f y‖ ∂μ) := by
  let F : (ℝ×ℝ)×(ℝ×ℝ)→ℝ:=fun w=>K (w.2-w.1)*f w.1
  have hFm : Measurable F:=(hKm.comp (measurable_snd.sub measurable_fst)).mul
    (hfm.comp measurable_fst)
  have he : (fun y=>∫z,‖F (y,z)‖)=fun y=>(∫z,‖K z‖)*‖f y‖ := by
    funext y
    simp only [F,norm_mul]
    rw [integral_mul_const,integral_sub_right_eq_self (fun z : ℝ×ℝ=>‖K z‖) y]
  have hi : Integrable F (μ.prod volume):=(integrable_prod_iff hFm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun y=>(hKi.comp_sub_right y).mul_const (f y)),by rw [he];exact hfi.norm.const_mul _⟩
  refine ⟨hi.integral_prod_right,?_⟩
  calc
    _≤∫z,∫y,‖F (y,z)‖ ∂μ := integral_mono hi.integral_prod_right.norm
      hi.norm.integral_prod_right (fun z=>norm_integral_le_integral_norm _)
    _=∫y,(∫z,‖F (y,z)‖) ∂μ := (integral_integral_swap hi.norm).symm
    _=_:=by rw [show (fun y=>∫z,‖F (y,z)‖)=_ from he,integral_const_mul]

/-- Actual directional differentiation under the integral. -/
theorem spatialWeightedConvolution_fderiv_apply
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁)
    (z v : ℝ×ℝ) :
    fderiv ℝ (spatialWeightedConvolution μ K f) z v=
      spatialWeightedConvolution μ (fun x=>fderiv ℝ K x v) f z := by
  rw [(spatialWeightedConvolution_hasFDerivAt μ K f hK hfm hfi B₀ B₁ hb₀ hb₁ z).fderiv]
  have hdc:=hK.continuous_fderiv (by norm_num)
  have hi : Integrable (fun y=>f y • fderiv ℝ K (z-y)) μ :=
    (hfi.norm.const_mul B₁).mono'
      ((hfm.smul (hdc.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (ae_of_all _ (fun y=>by rw [norm_smul];nlinarith [hb₁ (z-y),norm_nonneg (f y)]))
  change (∫y,f y • fderiv ℝ K (z-y) ∂μ) v=_
  rw [ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by simp only [ContinuousLinearMap.smul_apply,smul_eq_mul];exact mul_comm _ _)

/-- Measurable signed-kernel smoothing along the same occupation curve. -/
theorem spatialWeightedConvolution_variable_measurable
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (K : ℝ×(ℝ×ℝ)→ℝ) (hK : Measurable K)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialWeightedConvolution
      (q w.1 : Measure (ℝ×ℝ)) (fun y=>K (w.1,y)) (fun y=>f (w.1,y)) w.2) := by
  have hm : Measurable (fun w : (ℝ×(ℝ×ℝ))×(ℝ×ℝ)=>K (w.1.1,w.1.2-w.2)*f (w.1.1,w.2)):=
    (hK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=narrowContinuousKernel (fun w : ℝ×(ℝ×ℝ)=>q w.1) (hq.comp continuous_fst))).measurable

/-- The signed-kernel L1 estimate integrates over the genuine occupation
measure. Only the original coefficient's occupation integrability enters. -/
theorem spatialWeightedConvolution_integrable_occupation_norm_le
    (ν : Measure ℝ) [SFinite ν]
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (K : ℝ×(ℝ×ℝ)→ℝ) (hKm : Measurable K)
    (B : ℝ) (hB : 0≤B)
    (hKi : ∀ᵐt∂ν,Integrable (fun z=>K (t,z)) volume ∧ (∫z,‖K (t,z)‖)≤B)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hfm : Measurable f)
    (hf : Integrable f (ν⊗ₘ narrowContinuousKernel q hq)) :
    let G:=fun w : ℝ×(ℝ×ℝ)=>spatialWeightedConvolution (q w.1 : Measure (ℝ×ℝ))
      (fun y=>K (w.1,y)) (fun y=>f (w.1,y)) w.2
    Integrable G (ν.prod volume) ∧ (∫w,‖G w‖ ∂ν.prod volume)≤
      B*(∫w,‖f w‖ ∂(ν⊗ₘ narrowContinuousKernel q hq)) := by
  let G:=fun w : ℝ×(ℝ×ℝ)=>spatialWeightedConvolution (q w.1 : Measure (ℝ×ℝ))
      (fun y=>K (w.1,y)) (fun y=>f (w.1,y)) w.2
  have hGm : Measurable G:=spatialWeightedConvolution_variable_measurable q hq K hKm f hfm
  obtain ⟨hfs,hfi⟩:=(Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf
  have hs : ∀ᵐt∂ν,Integrable (fun z=>G (t,z)) volume ∧
      (∫z,‖G (t,z)‖)≤B*(∫y,‖f (t,y)‖ ∂(q t : Measure (ℝ×ℝ))) := by
    filter_upwards [hfs,hKi] with t ht hk
    have hh:=spatialWeightedConvolution_integrable_norm_le (q t : Measure (ℝ×ℝ)) _ _
      (hKm.comp (measurable_const.prodMk measurable_id)) hk.1
      (hfm.comp (measurable_const.prodMk measurable_id)) ht
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right hk.2 (integral_nonneg (fun _=>norm_nonneg _)))⟩
  have hti : Integrable (fun t=>∫z,‖G (t,z)‖) ν :=
    (hfi.const_mul B).mono' hGm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (hs.mono (fun t ht=>by rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))];exact ht.2))
  have hGi : Integrable G (ν.prod volume):=(integrable_prod_iff hGm.aestronglyMeasurable).mpr
    ⟨hs.mono (fun _ h=>h.1),hti⟩
  refine ⟨hGi,?_⟩
  rw [integral_prod _ hGi.norm,Measure.integral_compProd hf.norm,←integral_const_mul]
  exact integral_mono_ae hti (hfi.const_mul B) (hs.mono (fun _ h=>h.2))

end
end LSV
