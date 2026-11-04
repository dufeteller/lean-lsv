import LSV.SpatialGaussianFrechetBounds
import LSV.SpatialWeightedConvolutionC1
import LSV.SpatialGaussianCovarianceSmoothing

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Convolution of an arbitrary probability with its integrable signed
coefficient is genuinely C¹. The derivative is computed under the
integral, without assuming a density for the original probability. -/
theorem spatialGaussianLawWeight_contDiff_one (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ×ℝ))) :
    ContDiff ℝ 1 (spatialGaussianLawWeight μ A f) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianKernel_uniform_frechet_bound A A hA
  exact spatialWeightedConvolution_contDiff_one (μ : Measure (ℝ×ℝ))
    (spatialGaussianKernel A) f ((spatialGaussianKernel_contDiff A).of_le (by simp))
    hfm hfi B B (fun z=>(hb A ⟨le_rfl,le_rfl⟩ z).1)
    (fun z=>(hb A ⟨le_rfl,le_rfl⟩ z).2)

theorem spatialGaussianLawDensity_contDiff_one (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) : ContDiff ℝ 1 (spatialGaussianLawDensity μ A) :=
  spatialGaussianLawWeight_contDiff_one μ A hA (fun _=>1) measurable_const (integrable_const 1)

/-- The denominator never vanishes, so the actual averaged coefficient
inherits C¹ regularity on all of space. This is a spatial assertion at a
good time slice, not an assertion of time regularity. -/
theorem spatialGaussianConditionalWeight_contDiff_one (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ×ℝ))) :
    ContDiff ℝ 1 (spatialGaussianConditionalWeight μ A f) :=
  (spatialGaussianLawWeight_contDiff_one μ A hA f hfm hfi).div
    (spatialGaussianLawDensity_contDiff_one μ A hA)
    (fun z=>(spatialGaussianLawDensity_positive μ A hA z).ne')

/-- A single constant controls values and gradients over a compact
variance interval. The only dependence on the signed coefficient is its
true L¹ norm under the original law. -/
theorem spatialGaussianLawWeight_uniform_C1_bound (lo hi : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀ (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ),A∈Icc lo hi→
      ∀ f : ℝ×ℝ→ℝ,Measurable f→Integrable f (μ : Measure (ℝ×ℝ))→∀z,
      ‖spatialGaussianLawWeight μ A f z‖≤B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))) ∧
      ‖fderiv ℝ (spatialGaussianLawWeight μ A f) z‖≤B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianKernel_uniform_frechet_bound lo hi hlo
  refine ⟨B,hB,?_⟩
  intro μ A hA f hfm hfi z
  constructor
  · have hh:=norm_integral_le_of_norm_le
      (f:=fun y=>spatialGaussianKernel A (z-y)*f y) (hfi.norm.const_mul B)
      (ae_of_all (μ : Measure (ℝ×ℝ)) (fun y=>by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb A hA (z-y)).1 (norm_nonneg (f y))))
    simpa only [spatialGaussianLawWeight,integral_const_mul] using hh
  · exact spatialWeightedConvolution_fderiv_bound (μ : Measure (ℝ×ℝ))
      (spatialGaussianKernel A) f ((spatialGaussianKernel_contDiff A).of_le (by simp))
      hfm hfi B B (fun z=>(hb A hA z).1) (fun z=>(hb A hA z).2) z

end
end LSV
