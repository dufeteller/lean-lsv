import LSV.ScalarTerminalFrozenApproximation
import LSV.ScalarFrozenGaussianTestApproximation
import LSV.ScalarProbabilityKernelPairing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- The terminal-frozen kernel is an approximate identity, with its actual
mass defect included. The estimate is uniform in the source position. -/
theorem scalarTerminalFrozenGaussian_lipschitz_test_error
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z)))
    (f : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (B : ℝ) (hB : 0≤B) (hfb : ∀ y,|f y|≤B) :
    |(∫ y,f y*scalarTerminalFrozenGaussian a s t x y)-f x|≤
      B*(((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s))+
        (L:ℝ)*(Real.sqrt (hi*(t-s))+hi*(t-s)/2) := by
  have h₁ := scalarTerminalFrozenGaussian_bounded_pairing_difference a ha s t x lo hi T hst hlo hT hb K hK
    f hL.continuous.measurable B hB hfb
  have h₂ := scalarFrozenGaussian_lipschitz_test_error a ha s t x lo hi hst hlo
    (fun u hu=>hb u hu x) f L hL
  exact (abs_sub_le _ (∫ y,f y*scalarFrozenGaussian a s t x y) _).trans (add_le_add h₁ h₂)

/-- Approximation of evaluation survives integration against a varying
probability law, because the bound is uniform in x. -/
theorem scalarTerminalFrozenGaussian_lipschitz_law_error
    (μ : ProbabilityMeasure ℝ)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z)))
    (f : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (B : ℝ) (hB : 0≤B) (hfb : ∀ y,|f y|≤B) :
    |(∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a s t x y) ∂(μ:Measure ℝ))-
      (∫ x,f x ∂(μ:Measure ℝ))|≤
      B*(((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s))+
        (L:ℝ)*(Real.sqrt (hi*(t-s))+hi*(t-s)/2) := by
  let E := B*(((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s))+
    (L:ℝ)*(Real.sqrt (hi*(t-s))+hi*(t-s)/2)
  let G := fun x=>∫ y,f y*scalarTerminalFrozenGaussian a s t x y
  have hg : Measurable G := by
    have hm : Measurable (fun z : ℝ × ℝ=>scalarTerminalFrozenGaussian a s t z.1 z.2) :=
      (scalarTerminalFrozenGaussian_joint_measurable a ha).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    exact ((hL.continuous.measurable.comp measurable_snd).mul hm).stronglyMeasurable.integral_prod_right'.measurable
  have hbound (x) : ‖G x-f x‖≤E := scalarTerminalFrozenGaussian_lipschitz_test_error a ha s t x lo hi T
    hst hlo hT hb K hK f L hL B hB hfb
  have hiD : Integrable (fun x=>G x-f x) (μ:Measure ℝ) :=
    (integrable_const E).mono' (hg.sub hL.continuous.measurable).aestronglyMeasurable (ae_of_all _ hbound)
  have hif : Integrable f (μ:Measure ℝ) :=
    (integrable_const B).mono' hL.continuous.aestronglyMeasurable (ae_of_all _ hfb)
  have hiG : Integrable G (μ:Measure ℝ) :=
    (hiD.add hif).congr (ae_of_all _ (fun x=>sub_add_cancel _ _))
  rw [← integral_sub hiG hif]
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one,E] using
    norm_integral_le_of_norm_le_const (μ:=(μ:Measure ℝ)) (ae_of_all _ hbound)

/-- The true terminal pairing tends to the narrowly continuous marginal.
The sequence may approach t from any times in [0,t), not only a fixed grid. -/
theorem scalarTerminalFrozenGaussian_curve_pairing_tendsto
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t lo hi : ℝ)
    (ht : 0<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc 0 t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc 0 t),LipschitzWith K (fun z=>a (u,z)))
    (f : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (B : ℝ) (hB : 0≤B) (hfb : ∀ y,|f y|≤B)
    (r : ℕ → ℝ) (hr : ∀ n,r n∈Ico 0 t) (hrt : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n=>∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a (r n) t x y) ∂(q (r n):Measure ℝ))
      atTop (𝓝 (∫ x,f x ∂(q t:Measure ℝ))) := by
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hL.continuous B hfb
  have hcont : Continuous (fun s=>∫ x,f x ∂(q s:Measure ℝ)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hq
  have hbase := hcont.continuousAt.tendsto.comp hrt
  have hzero : Tendsto (fun n=>t-r n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x:=t)).sub hrt
  have herr : Tendsto (fun n=>B*(((K:ℝ)/2*scalarFrozenDefectConstant lo hi t)*Real.sqrt (t-r n))+
      (L:ℝ)*(Real.sqrt (hi*(t-r n))+hi*(t-r n)/2)) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hzero
    have hh := hzero.const_mul hi
    have hs' := Real.continuous_sqrt.continuousAt.tendsto.comp hh
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero,zero_div,add_zero] using
      ((hs.const_mul ((K:ℝ)/2*scalarFrozenDefectConstant lo hi t)).const_mul B).add
        ((hs'.add (hh.div_const 2)).const_mul (L:ℝ))
  have hd : Tendsto (fun n=>(∫ x,(∫ y,f y*scalarTerminalFrozenGaussian a (r n) t x y) ∂(q (r n):Measure ℝ))-
      (∫ x,f x ∂(q (r n):Measure ℝ))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n=>
    scalarTerminalFrozenGaussian_lipschitz_law_error (q (r n)) a ha (r n) t lo hi t
      (hr n).2 hlo (by linarith [(hr n).1])
      (fun u hu=>hb u ⟨(hr n).1.trans hu.1,hu.2⟩) K
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left (hr n).1) hK)
      f L hL B hB hfb) herr
  have hh := hd.add hbase
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hh

end
end LSV
