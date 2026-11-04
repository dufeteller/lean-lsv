import LSV.Classical.OriginalWholeSpaceCovariance

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Flux integrability is exactly coefficient integrability under the actual
occupation law, with no division by the possibly zero density. -/
theorem coefficient_integrable_occupation (f : ℝ×(ℝ×ℝ)→ℝ)
    (hfp : Integrable (fun w=>f w*C.density w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) :
    Integrable f ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  rw [C.occupation,integrable_withDensity_iff C.measurable.ennreal_ofReal
    (ae_of_all _ (fun w=>ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (C.nonnegative _)] using hfp

theorem coefficients_integrable_occupation (H : WholeSpaceGeneratorFluxes C) :
    let κ:=narrowContinuousKernel C.law C.continuous
    Integrable (d.wholeSpaceEffectiveVariance C.density) ((compactTimeMeasure d.T)⊗ₘκ) ∧
    Integrable (d.wholeSpaceMixedCovariance C.density) ((compactTimeMeasure d.T)⊗ₘκ) ∧
    Integrable (fun w=>d.eta (w.1,w.2.2)^2) ((compactTimeMeasure d.T)⊗ₘκ) ∧
    Integrable (fun w=>d.b (w.1,w.2.2)) ((compactTimeMeasure d.T)⊗ₘκ) := by
  have hA : Integrable (fun w=>d.wholeSpaceEffectiveVariance C.density w*C.density w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))):=by
    exact H.price_integrable.congr
      (ae_of_all _ (fun w=>d.wholeSpacePriceFlux_eq_density C.density w))
  have hm : Integrable (fun w=>d.wholeSpaceMixedCovariance C.density w*C.density w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))):=by
    apply H.mixed_integrable.congr
    have ht : ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),w.1∈Icc 0 d.T:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    exact ht.mono (fun w hw=>C.mixedFlux_eq_density H w hw)
  exact ⟨C.coefficient_integrable_occupation _ hA,C.coefficient_integrable_occupation _ hm,
    C.coefficient_integrable_occupation _ H.core.factor_integrable,
    C.coefficient_integrable_occupation _ H.core.drift_integrable⟩

/-- One common set of good time slices for every drift/covariance entry.
The original coefficients need not be bounded or smooth. -/
theorem coefficients_integrable_slices (H : WholeSpaceGeneratorFluxes C) :
    ∀ᵐ t ∂compactTimeMeasure d.T,
      Integrable (fun z=>d.wholeSpaceEffectiveVariance C.density (t,z)) (C.law t : Measure (ℝ×ℝ)) ∧
      Integrable (fun z=>d.wholeSpaceMixedCovariance C.density (t,z)) (C.law t : Measure (ℝ×ℝ)) ∧
      Integrable (fun z=>d.eta (t,z.2)^2) (C.law t : Measure (ℝ×ℝ)) ∧
      Integrable (fun z=>d.b (t,z.2)) (C.law t : Measure (ℝ×ℝ)) := by
  have h:=C.coefficients_integrable_occupation H
  filter_upwards [h.1.ae_of_compProd,h.2.1.ae_of_compProd,
    h.2.2.1.ae_of_compProd,h.2.2.2.ae_of_compProd] with t hA hm he hb
  exact ⟨hA,hm,he,hb⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
