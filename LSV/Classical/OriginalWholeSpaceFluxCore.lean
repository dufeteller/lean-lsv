import LSV.Classical.OriginalPositivePriceMarginal
import LSV.Classical.OriginalWholeSpaceCalibratedFlux
import LSV.Classical.OriginalWholeSpaceFactorFlux

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The conditional coefficient and three core flux limits belong to
the SAME concrete density/curve package. Price and mixed generator
multipliers, the global weak equation and SDE reconstruction are separate. -/
structure WholeSpaceFluxCore
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀) : Prop where
  marginal_positive : ∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
    0<wholeSpaceFactorIntegral C.density tx
  conditional_measurable : Measurable (d.wholeSpaceConditionalMoment C.density)
  conditional_positive : ∀ tx,0<d.wholeSpaceConditionalMoment C.density tx
  conditional_identification : ∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
    d.wholeSpaceConditionalMoment C.density tx=
      wholeSpaceFactorIntegral (fun w=>Real.exp (d.ell w)*C.density w) tx/
        wholeSpaceFactorIntegral C.density tx
  calibrated_integrable : Integrable
    (fun w=>Real.exp (d.ell w)*C.density w/d.wholeSpaceConditionalMoment C.density (w.1,w.2.1))
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  calibrated_mass : ∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
    (∫ y,Real.exp (d.ell (tx.1,(tx.2,y)))*C.density (tx.1,(tx.2,y))/
      d.wholeSpaceConditionalMoment C.density tx ∂volume)=wholeSpaceFactorIntegral C.density tx
  calibrated_strong : Tendsto (fun n=>∫ w,
    |wholeSpaceCalibratedFlux
      (d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n))
      (originalVarianceApproximation d.T (C.subsequence n) d.ell) w-
      Real.exp (d.ell w)*C.density w/d.wholeSpaceConditionalMoment C.density (w.1,w.2.1)|
    ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)
  drift_integrable : Integrable (fun w=>d.b (w.1,w.2.2)*C.density w)
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  factor_integrable : Integrable (fun w=>d.eta (w.1,w.2.2)^2*C.density w)
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  drift_strong : Tendsto (fun n=>∫ w,
    |originalDriftApproximation d.T (C.subsequence n) d.b (w.1,w.2.2)*
      d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w-
      d.b (w.1,w.2.2)*C.density w|
    ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)
  factor_strong : Tendsto (fun n=>∫ w,
    |(originalDiffusionApproximation d.T d.etaMax (C.subsequence n) d.eta (w.1,w.2.2))^2*
      d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w-
      d.eta (w.1,w.2.2)^2*C.density w|
    ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)

/-- All remaining premises of the core calibrated-flux limit, notably
strict positivity of the limiting price marginal, are discharged here. -/
theorem WholeSpaceDensityCurve.fluxCore
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    WholeSpaceFluxCore C := by
  have hq := C.factorIntegral_positive_ae K hK D DD hDm hDDm hb hsec hc
  obtain ⟨hMm,hM0,hMid,hFi,hFmass⟩:=d.periodicEntropyFamily_limit_conditional_moment
    hT lam hlampos μ₀ hi₀ C.subsequence C.strictMono C.density C.measurable C.nonnegative
      C.integrable C.strong_density
  have hFt := d.periodicEntropyFamily_calibrated_flux_tendsto hT lam hlampos μ₀ hi₀
    C.subsequence C.strictMono C.density C.measurable C.nonnegative C.integrable C.strong_density hq
  obtain ⟨hbi,hei,hbt,het⟩ := d.periodicEntropyFamily_factor_fluxes_tendsto
    hT lam hlampos μ₀ hi₀ C.subsequence C.strictMono C.density C.integrable C.strong_density
  refine ⟨hq,hMm,hM0,?_,hFi,hFmass,hFt,hbi,hei,hbt,het⟩
  filter_upwards [hq,hMid] with tx hqx hid
  exact hid (ne_of_gt hqx)

/-- Construct the common density, law curve and identified core fluxes
from the original real-factor assumptions. No approximation, solution,
compactness, moment bound, marginal positivity or convergence is an input. -/
theorem original_whole_space_flux_core
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,WholeSpaceFluxCore C := by
  obtain ⟨C⟩:=d.original_whole_space_density_curve hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec
  exact ⟨C,C.fluxCore hlam hi₀ K hK D DD hDm hDDm hb hsec hc⟩

end OriginalLSVCoefficientValues
end
end LSV
