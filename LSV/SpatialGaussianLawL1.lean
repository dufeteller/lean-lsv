import LSV.SpatialGaussianLawSmoothing

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- A change of the weight on a null set of the original law changes none
of its smoothed values. -/
theorem spatialGaussianLawWeight_congr_ae
    (μ:ProbabilityMeasure (ℝ×ℝ)) (A:ℝ) (f g:ℝ×ℝ→ℝ)
    (he:f=ᵐ[(μ:Measure (ℝ×ℝ))]g) (z:ℝ×ℝ) :
    spatialGaussianLawWeight μ A f z=spatialGaussianLawWeight μ A g z := by
  apply integral_congr_ae
  exact he.mono (fun y hy=>by dsimp only;rw [hy])

/-- Positivity of the Gaussian gives the pointwise absolute-value bound
for a signed weight. -/
theorem spatialGaussianLawWeight_norm_le
    (μ:ProbabilityMeasure (ℝ×ℝ)) (A:ℝ) (hA:0<A) (f:ℝ×ℝ→ℝ) (z:ℝ×ℝ) :
    ‖spatialGaussianLawWeight μ A f z‖≤spatialGaussianLawWeight μ A (fun y=>‖f y‖) z := by
  have h:=norm_integral_le_integral_norm (μ:=(μ:Measure (ℝ×ℝ)))
    (fun y=>spatialGaussianKernel A (z-y)*f y)
  simpa only [norm_mul,Real.norm_of_nonneg (spatialGaussianKernel_positive A hA _).le,
    spatialGaussianLawWeight] using h

/-- Gaussian smoothing contracts the actual L1 budget. The weight need
only be integrable under the original law, not bounded or Lebesgue
integrable, and no Borel version is imposed as an additional hypothesis. -/
theorem spatialGaussianLawWeight_integrable_norm_le
    (μ:ProbabilityMeasure (ℝ×ℝ)) (A:ℝ) (hA:0<A) (f:ℝ×ℝ→ℝ)
    (hf:Integrable f (μ:Measure (ℝ×ℝ))) :
    Integrable (spatialGaussianLawWeight μ A f) volume ∧
      (∫z,‖spatialGaussianLawWeight μ A f z‖)≤∫y,‖f y‖ ∂(μ:Measure (ℝ×ℝ)) := by
  let g:=hf.aestronglyMeasurable.mk f
  have hgm:Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he:f=ᵐ[(μ:Measure (ℝ×ℝ))]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hgi:Integrable g (μ:Measure (ℝ×ℝ)):=hf.congr he
  have hG:=spatialGaussianLawWeight_integrable_mass μ A hA g hgm hgi
  have hN:=spatialGaussianLawWeight_integrable_mass μ A hA (fun y=>‖g y‖) hgm.norm hgi.norm
  have hW:spatialGaussianLawWeight μ A f=spatialGaussianLawWeight μ A g:=
    funext (spatialGaussianLawWeight_congr_ae μ A f g he)
  refine ⟨hW.symm ▸ hG.1,?_⟩
  rw [hW,integral_congr_ae (he.mono (fun _ h=>congrArg norm h))]
  calc
    _≤∫z,spatialGaussianLawWeight μ A (fun y=>‖g y‖) z :=
      integral_mono hG.1.norm hN.1 (spatialGaussianLawWeight_norm_le μ A hA g)
    _=_:=hN.2

end
end LSV
