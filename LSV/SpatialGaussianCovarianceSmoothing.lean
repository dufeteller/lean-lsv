import LSV.SpatialGaussianLawSmoothing

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Normalised spatial smoothing against the actual current probability law. -/
def spatialGaussianConditionalWeight (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ)
    (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  spatialGaussianLawWeight μ ε f z/spatialGaussianLawDensity μ ε z

theorem spatialGaussianConditionalWeight_nonnegative
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε)
    (f : ℝ×ℝ→ℝ) (hf : ∀ᵐ y ∂(μ : Measure (ℝ×ℝ)),0≤f y) (z : ℝ×ℝ) :
    0≤spatialGaussianConditionalWeight μ ε f z := by
  apply div_nonneg _ (spatialGaussianLawDensity_positive μ ε hε z).le
  apply integral_nonneg_of_ae
  exact hf.mono (fun y hy=>mul_nonneg (spatialGaussianKernel_positive ε hε (z-y)).le hy)

/-- Multiplying by the genuinely positive smoothed density recovers the
actual convolved flux exactly. -/
theorem spatialGaussianConditionalWeight_flux
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε)
    (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) :
    spatialGaussianLawDensity μ ε z*spatialGaussianConditionalWeight μ ε f z=
      spatialGaussianLawWeight μ ε f z := by
  unfold spatialGaussianConditionalWeight
  field_simp [(spatialGaussianLawDensity_positive μ ε hε z).ne']

theorem spatialGaussianConditionalWeight_weighted_mass
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε)
    (f : ℝ×ℝ→ℝ) (hf : Measurable f) (hfi : Integrable f (μ : Measure (ℝ×ℝ))) :
    Integrable (fun z=>spatialGaussianLawDensity μ ε z*
      spatialGaussianConditionalWeight μ ε f z) volume ∧
    (∫ z,spatialGaussianLawDensity μ ε z*spatialGaussianConditionalWeight μ ε f z ∂volume)=
      ∫ y,f y ∂(μ : Measure (ℝ×ℝ)) := by
  simp only [spatialGaussianConditionalWeight_flux μ ε hε f]
  exact spatialGaussianLawWeight_integrable_mass μ ε hε f hf hfi

/-- Positive semidefiniteness survives convolution and normalisation.
No pointwise coefficient bound or moment of the underlying law is used. -/
theorem spatialGaussianConditionalCovariance_nonnegative
    (μ : ProbabilityMeasure (ℝ×ℝ)) (ε : ℝ) (hε : 0<ε)
    (a b c : ℝ×ℝ→ℝ)
    (ha : Integrable a (μ : Measure (ℝ×ℝ)))
    (hb : Integrable b (μ : Measure (ℝ×ℝ)))
    (hc : Integrable c (μ : Measure (ℝ×ℝ)))
    (hQ : ∀ᵐ y ∂(μ : Measure (ℝ×ℝ)),∀ u v : ℝ,
      0≤a y*u^2+2*b y*u*v+c y*v^2) (z : ℝ×ℝ) (u v : ℝ) :
    0≤spatialGaussianConditionalWeight μ ε a z*u^2+
      2*spatialGaussianConditionalWeight μ ε b z*u*v+
      spatialGaussianConditionalWeight μ ε c z*v^2 := by
  have haI:=spatialGaussianLawWeight_slice_integrable μ ε hε a ha z
  have hbI:=spatialGaussianLawWeight_slice_integrable μ ε hε b hb z
  have hcI:=spatialGaussianLawWeight_slice_integrable μ ε hε c hc z
  have hn : 0≤∫ y,spatialGaussianKernel ε (z-y)*(a y*u^2+2*b y*u*v+c y*v^2)
      ∂(μ : Measure (ℝ×ℝ)):=integral_nonneg_of_ae (hQ.mono (fun y hy=>
        mul_nonneg (spatialGaussianKernel_positive ε hε (z-y)).le (hy u v)))
  have he : (∫ y,spatialGaussianKernel ε (z-y)*(a y*u^2+2*b y*u*v+c y*v^2)
      ∂(μ : Measure (ℝ×ℝ)))=
      spatialGaussianLawWeight μ ε a z*u^2+
      spatialGaussianLawWeight μ ε b z*(2*u*v)+
      spatialGaussianLawWeight μ ε c z*v^2 := by
    rw [show (fun y=>spatialGaussianKernel ε (z-y)*(a y*u^2+2*b y*u*v+c y*v^2))=
      (fun y=>(spatialGaussianKernel ε (z-y)*a y)*u^2+
        (spatialGaussianKernel ε (z-y)*b y)*(2*u*v)+
        (spatialGaussianKernel ε (z-y)*c y)*v^2) by funext y; ring]
    have hs:=integral_add ((haI.mul_const (u^2)).add (hbI.mul_const (2*u*v)))
      (hcI.mul_const (v^2))
    have hs':=integral_add (haI.mul_const (u^2)) (hbI.mul_const (2*u*v))
    simp only [Pi.add_apply] at hs hs'
    rw [hs,hs']
    simp only [integral_mul_const,spatialGaussianLawWeight]
  rw [he] at hn
  convert div_nonneg hn (spatialGaussianLawDensity_positive μ ε hε z).le using 1 <;>
    unfold spatialGaussianConditionalWeight <;> ring

end
end LSV
