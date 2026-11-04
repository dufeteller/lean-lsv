import LSV.Classical.OriginalCenteredWeakEquation
import LSV.Classical.OriginalWholeSpaceGeneratorFlux
import LSV.WholeSpaceWeakTestBounds
import LSV.ConvergingPairings

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def wholeSpaceGeneratorFluxVector (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) : Fin 4→ℝ×(ℝ×ℝ)→ℝ :=
  ![d.wholeSpacePriceFlux p,d.wholeSpaceMixedFlux p,
    fun w=>d.eta (w.1,w.2.2)^2*p w,fun w=>d.b (w.1,w.2.2)*p w]

def wholeSpaceWeakGeneratorKernel (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (β : ℝ→ℝ) (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ∑ i : Fin 4,generatorTestWeights β φ i w*d.wholeSpaceGeneratorFluxVector p i w

/-- Strong convergence of each ACTUAL recentered periodic flux. This
links the original weak equations to the same physical flux limits. -/
theorem WholeSpaceDensityCurve.centered_generatorFluxes_tendsto
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C) (i : Fin 4) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    Integrable (d.wholeSpaceGeneratorFluxVector C.density i)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Tendsto (fun n=>∫ w,
      |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) i w-
        d.wholeSpaceGeneratorFluxVector C.density i w|
      ∂(compactTimeMeasure d.T).prod volume) atTop (𝓝 0) := by
  intro F
  have he (n : ℕ):=d.periodicEntropyFamily_centered_generatorFluxes hT lam hlam μ₀ (C.subsequence n)
  fin_cases i
  · refine ⟨H.price_integrable,?_⟩
    have heq : (fun n=>∫ w,
        |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 0 w-
          d.wholeSpacePriceFlux C.density w| ∂(compactTimeMeasure d.T).prod volume)=
        (fun n=>∫ w,|d.physicalPriceFlux hT lam hlam μ₀ (C.subsequence n) w-
          d.wholeSpacePriceFlux C.density w| ∂(compactTimeMeasure d.T).prod volume) := by
      funext n
      apply integral_congr_ae
      filter_upwards [he n] with w hw
      change |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 0 w-_|=_
      rw [hw.1]
      rfl
    change Tendsto (fun n=>∫ w,
      |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 0 w-
        d.wholeSpacePriceFlux C.density w| ∂(compactTimeMeasure d.T).prod volume) atTop _
    rw [heq]
    exact H.price_strong
  · refine ⟨H.mixed_integrable,?_⟩
    have heq : (fun n=>∫ w,
        |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 1 w-
          d.wholeSpaceMixedFlux C.density w| ∂(compactTimeMeasure d.T).prod volume)=
        (fun n=>∫ w,|d.physicalMixedFlux hT lam hlam μ₀ (C.subsequence n) w-
          d.wholeSpaceMixedFlux C.density w| ∂(compactTimeMeasure d.T).prod volume) := by
      funext n
      apply integral_congr_ae
      filter_upwards [he n] with w hw
      change |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 1 w-_|=_
      rw [hw.2.1]
      rfl
    change Tendsto (fun n=>∫ w,
      |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 1 w-
        d.wholeSpaceMixedFlux C.density w| ∂(compactTimeMeasure d.T).prod volume) atTop _
    rw [heq]
    exact H.mixed_strong
  · refine ⟨H.core.factor_integrable,?_⟩
    convert H.core.factor_strong using 1
    funext n
    apply integral_congr_ae
    filter_upwards [he n] with w hw
    change |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 2 w-_|=_
    rw [hw.2.2.1]
    rfl
  · refine ⟨H.core.drift_integrable,?_⟩
    convert H.core.drift_strong using 1
    funext n
    apply integral_congr_ae
    filter_upwards [he n] with w hw
    change |(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) 3 w-_|=_
    rw [hw.2.2.2]
    rfl

theorem WholeSpaceDensityCurve.temporal_pairing_tendsto
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (γ : ℝ→ℝ) (hγ : Continuous γ)
    (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun w=>γ w.1*φ w.2*C.density w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Tendsto (fun n=>∫ w,γ w.1*φ w.2*
      d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w
      ∂(compactTimeMeasure d.T).prod volume) atTop
      (𝓝 (∫ w,γ w.1*φ w.2*C.density w ∂(compactTimeMeasure d.T).prod volume)) := by
  obtain ⟨B,hB,hBb⟩:=wholeSpace_temporal_test_bound d.T γ hγ φ hφ hc
  exact l1_weighted_pairing_tendsto
    (fun n=>d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n))
    C.density (fun w=>γ w.1*φ w.2)
    (fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam μ₀ (C.subsequence n))
    C.integrable ((hγ.comp continuous_fst).mul (hφ.comp continuous_snd)).aestronglyMeasurable
    B hB hBb C.strong_density

theorem WholeSpaceDensityCurve.generator_pairing_tendsto
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C) (β : ℝ→ℝ) (hβ : Continuous β)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    Integrable (d.wholeSpaceWeakGeneratorKernel C.density β φ)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Tendsto (fun n=>∫ w,(F.systems (C.subsequence n)).centeredActualGeneratorKernel
      (F.limit (C.subsequence n)) β φ w ∂(compactTimeMeasure d.T).prod volume) atTop
      (𝓝 (∫ w,d.wholeSpaceWeakGeneratorKernel C.density β φ w
        ∂(compactTimeMeasure d.T).prod volume)) := by
  intro F
  let fn:=fun n i=>(F.systems (C.subsequence n)).centeredActualFluxes (F.limit (C.subsequence n)) i
  let flux:=d.wholeSpaceGeneratorFluxVector C.density
  let μ:=(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  obtain ⟨B,hB,hBb⟩:=wholeSpace_generator_test_bound d.T β hβ φ hφ hc
  have hiFlux (n : ℕ) (i : Fin 4) : Integrable (fn n i) μ :=
    (F.systems (C.subsequence n)).centeredActualFluxes_integrable
      (d.classicalScalarCurve_profile hT (C.subsequence n) lam hlam μ₀) (F.limit (C.subsequence n)) i
  have hW (i : Fin 4) : AEStronglyMeasurable (generatorTestWeights β φ i) μ :=
    (generatorTestWeights_continuous β hβ φ hφ i).aestronglyMeasurable
  have hp (i : Fin 4) := l1_weighted_pairing_tendsto (fun n=>fn n i) (flux i)
    (generatorTestWeights β φ i) (fun n=>hiFlux n i)
    (C.centered_generatorFluxes_tendsto H i).1 (hW i) B hB (hBb i)
    (C.centered_generatorFluxes_tendsto H i).2
  have hin (n : ℕ) (i : Fin 4) : Integrable (fun w=>generatorTestWeights β φ i w*fn n i w) μ :=
    (hiFlux n i).bdd_mul (hW i) ((hBb i).mono (fun w hw=>by simpa only [Real.norm_eq_abs] using hw))
  refine ⟨integrable_finsetSum _ (fun i _=>(hp i).1),?_⟩
  have hh:=tendsto_finsetSum Finset.univ (fun i _=>(hp i).2)
  change Tendsto (fun n=>∫ w,∑ i : Fin 4,generatorTestWeights β φ i w*fn n i w ∂μ)
    atTop (𝓝 (∫ w,∑ i : Fin 4,generatorTestWeights β φ i w*flux i w ∂μ))
  simp_rw [integral_finsetSum _ (fun i _=>hin _ i),
    integral_finsetSum _ (fun i _=>(hp i).1)]
  exact hh

theorem WholeSpaceDensityCurve.initial_pairing_tendsto
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n=>∫ z,φ z
      ∂(d.periodicEntropyFamilyLaw hT lam hlam μ₀ (C.subsequence n) 0 : Measure (ℝ×ℝ)))
      atTop (𝓝 (∫ z,φ z ∂(μ₀ : Measure (ℝ×ℝ)))) := by
  obtain ⟨A,hA⟩:=hφ.bounded_above_of_compact_support hc
  let Φ : (ℝ×ℝ)→ᵇℝ:=BoundedContinuousFunction.ofNormedAddCommGroup φ hφ A hA
  have hh:=(C.law_limit Φ).tendsto_at ⟨0,le_rfl,hT.le⟩
  change Tendsto (fun n=>∫ z,φ z
    ∂(d.periodicEntropyFamilyLaw hT lam hlam μ₀ (C.subsequence n) 0 : Measure (ℝ×ℝ)))
    atTop (𝓝 (∫ z,φ z ∂(C.law 0 : Measure (ℝ×ℝ)))) at hh
  rwa [C.initial] at hh

theorem normalized_eventual_identity
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (β β' : ℝ→ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hd : ∀ t,HasDerivAt β (β' t) t) (ht : β d.T=0) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    ∀ᶠ n : ℕ in atTop,
      (∫ w,β' w.1*φ w.2*d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w
        ∂(compactTimeMeasure d.T).prod volume)+
      (∫ w,(F.systems n).centeredActualGeneratorKernel (F.limit n) β φ w
        ∂(compactTimeMeasure d.T).prod volume)+
      β 0*(∫ z,φ z ∂(d.periodicEntropyFamilyLaw hT lam hlam μ₀ n 0 : Measure (ℝ×ℝ)))=0 := by
  exact (d.periodicEntropyFamily_centered_weak_equation hT lam hlam μ₀ φ hφ hc
    β β' K hβ hβ' hd ht).mono (fun n hn=>hn.2.2)


end OriginalLSVCoefficientValues
end
end LSV
