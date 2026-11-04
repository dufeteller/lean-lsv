import LSV.ScalarParametrixMixtureDensity
import LSV.GaussianSignedKernelIntegration

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The source slice is integrable against any initial probability,
without a density or a position moment for that probability. -/
theorem gaussianBoundedKernel_probability_integrable
    (P : SignedParabolicKernel) (hP : Measurable P)
    (T c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hb : HasGaussianKernelBound P T c 1 B)
    (μ : ProbabilityMeasure ℝ) (s t y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Integrable (fun x=>P ((s,t),(x,y))) (μ:Measure ℝ) := by
  have hm : Measurable (fun x=>P ((s,t),(x,y))) := hP.comp (by fun_prop)
  apply (integrable_const (B*gaussianHeatKernel (c*(t-s)) 0)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro x
  have h := hb s t hs hst ht x y
  simp only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] at h
  simpa only [Real.norm_eq_abs] using h.trans (mul_le_mul_of_nonneg_left
    (gaussianHeatKernel_le_center _ (x-y) (mul_pos hc (sub_pos.mpr hst))) hB)

/-- Strict positivity of a transition kernel survives averaging over an
arbitrary initial probability. Integrability is derived from its envelope. -/
theorem gaussianBoundedKernel_probability_integral_pos
    (P : SignedParabolicKernel) (hP : Measurable P)
    (T c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hb : HasGaussianKernelBound P T c 1 B)
    (μ : ProbabilityMeasure ℝ) (s t y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T)
    (hpos : ∀x,0<P ((s,t),(x,y))) :
    0<∫x,P ((s,t),(x,y)) ∂(μ:Measure ℝ) := by
  rw [integral_pos_iff_support_of_nonneg (fun x=>(hpos x).le)
    (gaussianBoundedKernel_probability_integrable P hP T c B hc hB hb μ s t y hs hst ht)]
  have he : Function.support (fun x=>P ((s,t),(x,y)))=univ := by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact ne_of_gt (hpos x)
  rw [he,measure_univ]
  exact zero_lt_one

/-- The concrete initial mixture is positive at every spatial point as
soon as the separate global kernel theorem has established its sign. -/
theorem scalarParametrixInitialMixture_pos
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀s∈Icc 0 T,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀s∈Icc 0 T,LipschitzWith K (fun z=>a (s,z)))
    (μ : ProbabilityMeasure ℝ) (t : ℝ) (ht : t∈Ioc 0 T)
    (hpos : ∀x y,0<scalarSignedParametrix a ((0,t),(x,y))) :
    ∀y,0<scalarParametrixInitialMixture a μ (t,y) := by
  intro y
  exact gaussianBoundedKernel_probability_integral_pos _ (scalarSignedParametrix_measurable a ha)
    T (4*hi) _ (by positivity)
    (mul_nonneg (scalarFrozenLeadingBudget_nonneg lo hi T) (gaussianTimeGlobalBudget_pos _ T).le)
    (scalarSignedParametrix_global_gaussian_bound a ha lo hi T hlo hhi hb K hK)
    μ 0 t y le_rfl ht.1 ht.2 (fun x=>hpos x y)

/-- A global positive-kernel result and the proved mixture identification
give one Borel density, strictly positive at every positive time and point,
representing the same Fokker--Planck curve at every such time. -/
theorem HasScalarScoreDensityCurve.positiveParametrixMixture
    {q : ℝ → ProbabilityMeasure ℝ} {a : ℝ × ℝ → ℝ} {T : ℝ}
    (hcurve : HasScalarScoreDensityCurve q a T) (ha : Measurable a)
    (lo hi : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀s∈Icc 0 T,∀z,lo≤a (s,z) ∧ a (s,z)≤hi)
    (K : ℝ≥0) (hK : ∀s∈Icc 0 T,LipschitzWith K (fun z=>a (s,z)))
    (hpos : ∀t∈Ioc 0 T,∀x y,0<scalarSignedParametrix a ((0,t),(x,y))) :
    Measurable (scalarParametrixInitialMixture a (q 0)) ∧
    (∀t∈Ioc 0 T,∀y,0<scalarParametrixInitialMixture a (q 0) (t,y)) ∧
    HasScalarMixedParametrixDensityCurve q a T := by
  refine ⟨scalarParametrixInitialMixture_measurable a ha (q 0),?_,
    hcurve.signedParametrixMixture ha lo hi hlo hb K hK⟩
  intro t ht
  exact scalarParametrixInitialMixture_pos a ha lo hi T hlo hhi hb K hK (q 0) t ht (hpos t ht)

end
end LSV
