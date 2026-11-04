import LSV.Classical.OriginalWholeSpaceWeakPairings

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem WholeSpaceDensityCurve.subsequence_approximate_equation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (β β' : ℝ→ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hd : ∀ t,HasDerivAt β (β' t) t) (ht : β d.T=0) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    ∀ᶠ n : ℕ in atTop,
      (∫ w,β' w.1*φ w.2*d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w
        ∂(compactTimeMeasure d.T).prod volume)+
      (∫ w,(F.systems (C.subsequence n)).centeredActualGeneratorKernel (F.limit (C.subsequence n)) β φ w
        ∂(compactTimeMeasure d.T).prod volume)+
      β 0*(∫ z,φ z ∂(d.periodicEntropyFamilyLaw hT lam hlam μ₀ (C.subsequence n) 0 : Measure (ℝ×ℝ)))=0 := by
  exact C.strictMono.tendsto_atTop.eventually
    (d.normalized_eventual_identity hT lam hlam μ₀ φ hφ hc β β' K hβ hβ' hd ht)


/-- The nonlinear Fokker--Planck equation on the whole space, with its
original initial law, follows from the actual approximation equations.
Every integrability and limiting pairing is proved for the same density. -/
theorem WholeSpaceDensityCurve.weak_equation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (β β' : ℝ→ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hd : ∀ t,HasDerivAt β (β' t) t) (hterm : β d.T=0) :
    Integrable (fun w=>β' w.1*φ w.2*C.density w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Integrable (d.wholeSpaceWeakGeneratorKernel C.density β φ)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    (∫ w,β' w.1*φ w.2*C.density w ∂(compactTimeMeasure d.T).prod volume)+
      (∫ w,d.wholeSpaceWeakGeneratorKernel C.density β φ w ∂(compactTimeMeasure d.T).prod volume)+
      β 0*(∫ z,φ z ∂(μ₀ : Measure (ℝ×ℝ)))=0 := by
  refine ⟨(C.temporal_pairing_tendsto β' hβ' φ hφ.continuous hc).1,
    (C.generator_pairing_tendsto H β hβ.continuous φ hφ hc).1,?_⟩
  exact three_pairings_limit_eq_zero _ _ _ _ _ _ (β 0)
    (C.temporal_pairing_tendsto β' hβ' φ hφ.continuous hc).2
    (C.generator_pairing_tendsto H β hβ.continuous φ hφ hc).2
    (C.initial_pairing_tendsto φ hφ.continuous hc)
    (C.subsequence_approximate_equation φ hφ hc β β' K hβ hβ' hd hterm)

end OriginalLSVCoefficientValues
end
end LSV
