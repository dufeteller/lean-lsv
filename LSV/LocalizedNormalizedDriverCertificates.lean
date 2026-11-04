import LSV.LocalizedNormalizedInverseOnStops
import LSV.LocalizedNormalizedPair

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual normalization construction retains its original stopped-driver
certificates. These conclusions are needed to glue the inverse integrals;
they are obtained from the finite-piece construction, not assumed. -/
theorem local_drivers_exists_normalized_pair_with_driver_certificates
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (L R:d.PositiveLocalBracketDriver hT μ ℱ)
    (C ρ:Icc (0:ℝ) d.T→Ω→ℝ)
    (hCc:∀ω,Continuous (C · ω)) (hC0:∀ω,C ⟨0,le_rfl,hT.le⟩ ω=0)
    (hρ:IsStronglyProgressive ℱ ρ) (hρb:∀t ω,|ρ t ω|≤1)
    (hCe:∀ᵐω∂μ,∀t,C t ω=d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun u ω=>ρ u ω*Real.sqrt (L.density u ω)*Real.sqrt (R.density u ω))) t ω)
    (hC:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
      (fun t ω=>L.driver t ω*R.driver t ω-C t ω) μ) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
        (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐω∂μ,Monotone (σ · ω)) ∧
      (∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) ∧
      ∃W B:Ω→C(Icc (0:ℝ) d.T,ℝ),
        d.NormalizedLocalPairOnStops hT μ ℱ L R ρ σ W B ∧
        d.FiniteBracketDriverOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
          (d.progressiveRealExtension hT.le L.density) σ ∧
        d.FiniteBracketDriverOnStops hT.le μ (relativeCompletedFiltration μ ℱ) R.driver
          (d.progressiveRealExtension hT.le R.density) σ := by
  let c:=fun t ω=>ρ t ω*Real.sqrt (L.density t ω)*Real.sqrt (R.density t ω)
  have hc:IsStronglyProgressive ℱ c:=fun t=>
    ((hρ t).mul ((L.density_progressive t).measurable.sqrt.stronglyMeasurable)).mul
      ((R.density_progressive t).measurable.sqrt.stronglyMeasurable)
  obtain ⟨σ,hσ,hm,he,W,B,hW,hB,hLD,hRD,hWB⟩:=d.local_vector_exists_continuous_integrals_with_driver_certificates hT μ ℱ
    L.normalizedInput R.normalizedInput C c hCc hC0 hc hCe hC
    (fun t ω=>correlation_bracket_density_psd _ _ _ (L.density_positive t ω).le
      (R.density_positive t ω).le (hρb t ω))
  have hN:d.NormalizedLocalPairOnStops hT μ ℱ L R ρ σ W B := by
    refine ⟨hW,hB,?_,?_,?_⟩
    · intro n
      have hh:=hW.integral_compensator n
      change Martingale (fun t ω=>(W ω (min t (σ n ω)))^2-
        (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le L.normalizingIntegrand s ω)^2*
          d.stoppedBracketDensity (d.progressiveRealExtension hT.le L.density) (σ n) s ω)) _ μ at hh
      simpa only [L.normalized_stopped_energy] using hh
    · intro n
      have hh:=hB.integral_compensator n
      change Martingale (fun t ω=>(B ω (min t (σ n ω)))^2-
        (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le R.normalizingIntegrand s ω)^2*
          d.stoppedBracketDensity (d.progressiveRealExtension hT.le R.density) (σ n) s ω)) _ μ at hh
      simpa only [R.normalized_stopped_energy] using hh
    · intro n
      have hh:=hWB n
      change Martingale (fun t ω=>W ω (min t (σ n ω))*B ω (min t (σ n ω))-
        (∫s in Ioc 0 t.1,d.progressiveRealExtension hT.le L.normalizingIntegrand s ω*
          d.progressiveRealExtension hT.le R.normalizingIntegrand s ω*
          d.stoppedBracketDensity (d.progressiveRealExtension hT.le
            (fun u ω=>ρ u ω*Real.sqrt (L.density u ω)*Real.sqrt (R.density u ω))) (σ n) s ω)) _ μ at hh
      simpa only [L.normalized_stopped_cross_energy R ρ] using hh
  
  exact ⟨σ,hσ,hm,he,W,B,hN,hLD,hRD⟩

end OriginalLSVCoefficientValues
end
end LSV
