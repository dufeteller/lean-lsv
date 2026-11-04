import LSV.Classical.OriginalWholeSpaceLawEquation
import LSV.SpatialCutoffGeneratorConvergence

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem wholeSpaceWeakGeneratorKernel_one (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (φ : ℝ×ℝ→ℝ) :
    d.wholeSpaceWeakGeneratorKernel p (fun _=>1) φ=
      spatialFluxGeneratorPairing (d.wholeSpaceGeneratorFluxVector p) φ:=by
  funext w
  unfold wholeSpaceWeakGeneratorKernel spatialFluxGeneratorPairing
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  fin_cases i <;> simp [generatorTestWeights,spatialGeneratorJet]

namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C)
include H

theorem generatorMoment_integrable_bounded (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (B : ℝ) (hB : 0≤B) (hb : ∀ i z,|spatialTestJet φ i z|≤B) :
    Integrable (C.generatorMoment φ) (compactTimeMeasure d.T) := by
  have hh:=spatialFluxGeneratorPairing_integrable
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
    (d.wholeSpaceGeneratorFluxVector C.density) (fun i=>(C.centered_generatorFluxes_tendsto H i).1)
    φ hφ B hB hb
  rw [←d.wholeSpaceWeakGeneratorKernel_one] at hh
  exact hh.integral_prod_left

theorem generatorMoment_cutoff_integral_tendsto (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (B : ℝ) (hB : 0≤B) (hb : ∀ i z,|spatialTestJet φ i z|≤B)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    Tendsto (fun n=>∫ s in 0..t,C.generatorMoment (spatialCutoffTest n φ) s) atTop
      (𝓝 (∫ s in 0..t,C.generatorMoment φ s)) := by
  let ν:=(volume.restrict (Ioc 0 t)).prod (volume : Measure (ℝ×ℝ))
  have hν : ν≤(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)):=by
    apply Measure.prod_mono _ le_rfl
    change volume.restrict (Ioc 0 t)≤volume.restrict (Icc 0 d.T)
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le,hs.2.trans ht.2⟩
  have hi (i : Fin 4) : Integrable (d.wholeSpaceGeneratorFluxVector C.density i) ν:=
    ((C.centered_generatorFluxes_tendsto H i).1).mono_measure hν
  have he (ψ : ℝ×ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ) (A : ℝ) (hA : 0≤A)
      (hψb : ∀ i z,|spatialTestJet ψ i z|≤A) :
      (∫ s in 0..t,C.generatorMoment ψ s)=
        ∫ w,spatialFluxGeneratorPairing (d.wholeSpaceGeneratorFluxVector C.density) ψ w ∂ν:=by
    have hfi:=spatialFluxGeneratorPairing_integrable ν _ hi ψ hψ A hA hψb
    rw [intervalIntegral.integral_of_le ht.1]
    rw [integral_prod _ hfi]
    simp only [generatorMoment,d.wholeSpaceWeakGeneratorKernel_one]
  obtain ⟨M,hM,hMb⟩:=spatialCutoffTest_uniform_jet_bound φ hφ B hB hb
  have hh:=spatialFluxGeneratorPairing_cutoff_tendsto ν _ hi φ hφ B hB hb
  simpa only [he φ hφ B hB hb,funext (fun n=>he (spatialCutoffTest n φ)
    (spatialCutoffTest_smooth n φ hφ) M hM (hMb n))] using hh

/-- The true Fokker--Planck equation extends to smooth bounded tests with
bounded derivatives of order at most two. The cutoff errors are controlled
by the already proved L¹ fluxes; no position moment is introduced. -/
theorem law_equation_bounded (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (B : ℝ) (hB : 0≤B) (hb : ∀ i z,|spatialTestJet φ i z|≤B)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∫ z,φ z ∂(C.law t : Measure (ℝ×ℝ)))=
      (∫ z,φ z ∂(μ₀ : Measure (ℝ×ℝ)))+
      ∫ s in 0..t,∫ z,d.wholeSpaceGenerator C.density φ (s,z)
        ∂(C.law s : Measure (ℝ×ℝ)) := by
  have hf : ∀ z,|φ z|≤B:=hb 0
  have h1:=spatialCutoffTest_probability_pairing_tendsto (C.law t) φ hφ.continuous B hf
  have h0:=spatialCutoffTest_probability_pairing_tendsto μ₀ φ hφ.continuous B hf
  have hG:=C.generatorMoment_cutoff_integral_tendsto H φ hφ B hB hb t ht
  have he : (∫ z,φ z ∂(C.law t : Measure (ℝ×ℝ)))=
      (∫ z,φ z ∂(μ₀ : Measure (ℝ×ℝ)))+∫ s in 0..t,C.generatorMoment φ s:=by
    apply tendsto_nhds_unique h1
    apply (h0.add hG).congr'
    exact Filter.Eventually.of_forall (fun n=>by
      have hh:=C.lawMoment_initial_evolution H (spatialCutoffTest n φ)
        (spatialCutoffTest_smooth n φ hφ) (spatialCutoffTest_compact n φ) t ht
      linarith only [hh])
  rw [he]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  apply (C.generatorMoment_eq_law H φ).filter_mono
  apply ae_mono
  change volume.restrict (Ioc 0 t)≤volume.restrict (Icc 0 d.T)
  apply Measure.restrict_mono _ le_rfl
  intro s hs
  exact ⟨hs.1.le,hs.2.trans ht.2⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
