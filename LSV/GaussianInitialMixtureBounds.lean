import LSV.ScalarParametrixPositiveMixture

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A reference Gaussian is integrable against every probability law,
including singular laws and laws without moments. -/
theorem gaussianHeatKernel_probability_integrable
    (μ : ProbabilityMeasure ℝ) (V y : ℝ) (hV : 0<V) :
    Integrable (fun x=>gaussianHeatKernel V (x-y)) (μ:Measure ℝ) := by
  have hm : Measurable (fun x=>gaussianHeatKernel V (x-y)) := by
    unfold gaussianHeatKernel
    fun_prop
  apply (integrable_const (gaussianHeatKernel V 0)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    simpa only [Real.norm_eq_abs,abs_of_pos (gaussianHeatKernel_pos V (x-y) hV)] using
      gaussianHeatKernel_le_center V (x-y) hV)

/-- The Gaussian upper estimate for a mixed law retains the entire initial
law in the convolution; it does not impose an artificial Gaussian tail on
an arbitrary initial probability. -/
theorem gaussianBoundedKernel_probability_integral_abs_le_mixture
    (P : SignedParabolicKernel) (hP : Measurable P)
    (T c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hb : HasGaussianKernelBound P T c 1 B)
    (μ : ProbabilityMeasure ℝ) (s t y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    |∫x,P ((s,t),(x,y)) ∂(μ:Measure ℝ)|≤
      B*∫x,gaussianHeatKernel (c*(t-s)) (x-y) ∂(μ:Measure ℝ) := by
  have hpi:=gaussianBoundedKernel_probability_integrable P hP T c B hc hB hb μ s t y hs hst ht
  have hgi:=gaussianHeatKernel_probability_integrable μ (c*(t-s)) y (by positivity)
  have hh:=integral_mono_ae hpi.norm (hgi.const_mul B) (ae_of_all _ (fun x=>by
    simpa only [Real.norm_eq_abs,gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] using hb s t hs hst ht x y))
  have hn:=norm_integral_le_integral_norm (μ:=(μ:Measure ℝ)) (fun x=>P ((s,t),(x,y)))
  rw [Real.norm_eq_abs] at hn
  exact hn.trans (by simpa only [integral_const_mul] using hh)

/-- The unnormalized Gaussian appearing in the global lower estimate is
bounded by one, so its initial-law average never requires a moment. -/
theorem gaussianExponential_probability_integrable
    (μ : ProbabilityMeasure ℝ) (τ C y : ℝ) (hτ : 0<τ) (hC : 0≤C) :
    Integrable (fun x=>Real.exp (-C*|x-y|^2/τ)) (μ:Measure ℝ) := by
  have hm : Measurable (fun x=>Real.exp (-C*|x-y|^2/τ)) := by fun_prop
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sq_nonneg _)) hτ.le

/-- A true kernel lower estimate transfers to any initial probability by
integration. The same Gaussian envelope proves integrability of the kernel. -/
theorem gaussianBoundedKernel_probability_integral_lower_mixture
    (P : SignedParabolicKernel) (hP : Measurable P)
    (T c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hb : HasGaussianKernelBound P T c 1 B)
    (μ : ProbabilityMeasure ℝ) (s t y A C : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T)
    (hC : 0≤C)
    (hlower : ∀x,A/Real.sqrt (t-s)*Real.exp (-C*|x-y|^2/(t-s))≤P ((s,t),(x,y))) :
    A/Real.sqrt (t-s)*(∫x,Real.exp (-C*|x-y|^2/(t-s)) ∂(μ:Measure ℝ))≤
      ∫x,P ((s,t),(x,y)) ∂(μ:Measure ℝ) := by
  have hpi:=gaussianBoundedKernel_probability_integrable P hP T c B hc hB hb μ s t y hs hst ht
  have hgi:=gaussianExponential_probability_integrable μ (t-s) C y (sub_pos.mpr hst) hC
  have hh:=integral_mono_ae (hgi.const_mul (A/Real.sqrt (t-s))) hpi (ae_of_all _ hlower)
  simpa only [integral_const_mul] using hh

/-- Concrete upper estimate for the same initial-mixture density already
identified with the scalar law. Its initial distribution stays arbitrary. -/
theorem scalarParametrixInitialMixture_gaussian_upper
    (a : ℝ × ℝ→ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀s∈Icc 0 T,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀s∈Icc 0 T,LipschitzWith K (fun z=>a (s,z)))
    (μ : ProbabilityMeasure ℝ) (t : ℝ) (ht : t∈Ioc 0 T) (y : ℝ) :
    |scalarParametrixInitialMixture a μ (t,y)|≤
      (scalarFrozenLeadingBudget lo hi T*gaussianTimeGlobalBudget (scalarFrozenDefectBudget lo hi T K) T)*
        ∫x,gaussianHeatKernel (4*hi*t) (x-y) ∂(μ:Measure ℝ) := by
  simpa only [scalarParametrixInitialMixture,sub_zero] using
    gaussianBoundedKernel_probability_integral_abs_le_mixture _ (scalarSignedParametrix_measurable a ha)
      T (4*hi) _ (by positivity)
      (mul_nonneg (scalarFrozenLeadingBudget_nonneg lo hi T) (gaussianTimeGlobalBudget_pos _ T).le)
      (scalarSignedParametrix_global_gaussian_bound a ha lo hi T hlo hhi hb K hK) μ 0 t y le_rfl ht.1 ht.2


/-- Quantitative lower estimate in the initial-mixture form appropriate to
an arbitrary initial law. The separate transition theorem supplies hlower. -/
theorem scalarParametrixInitialMixture_gaussian_lower
    (a : ℝ × ℝ→ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀s∈Icc 0 T,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀s∈Icc 0 T,LipschitzWith K (fun z=>a (s,z)))
    (μ : ProbabilityMeasure ℝ) (t : ℝ) (ht : t∈Ioc 0 T) (y A C : ℝ) (hC : 0≤C)
    (hlower : ∀x,A/Real.sqrt t*Real.exp (-C*|x-y|^2/t)≤scalarSignedParametrix a ((0,t),(x,y))) :
    A/Real.sqrt t*(∫x,Real.exp (-C*|x-y|^2/t) ∂(μ:Measure ℝ))≤
      scalarParametrixInitialMixture a μ (t,y) := by
  have hlow : ∀x,A/Real.sqrt (t-0)*Real.exp (-C*|x-y|^2/(t-0))≤
      scalarSignedParametrix a ((0,t),(x,y)) := by simpa only [sub_zero] using hlower
  simpa only [scalarParametrixInitialMixture,sub_zero] using
    gaussianBoundedKernel_probability_integral_lower_mixture _ (scalarSignedParametrix_measurable a ha)
      T (4*hi) _ (by positivity)
      (mul_nonneg (scalarFrozenLeadingBudget_nonneg lo hi T) (gaussianTimeGlobalBudget_pos _ T).le)
      (scalarSignedParametrix_global_gaussian_bound a ha lo hi T hlo hhi hb K hK)
      μ 0 t y A C le_rfl ht.1 ht.2 hC hlow

end
end LSV
