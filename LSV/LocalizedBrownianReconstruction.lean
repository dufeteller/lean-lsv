import LSV.LocalizedNormalizedInverseOnStops
import LSV.LocalizedNormalizedBrownianPair

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Full Brownian reconstruction of the same two positive-bracket local
conductors: reciprocal-root normalization, Brownian laws, actual correlation,
and inverse square-root integrals all share the same constructed localizers.
No positive uniform lower bound or inverse moment is assumed. The original
conductors remain inputs; their construction from a Fokker--Planck equation
is a separate superposition problem. -/
theorem local_drivers_exists_brownian_reconstruction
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
        FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t ω=>W ω t) ∧
        FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
        Martingale (fun t ω=>W ω t*B ω t-
          d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω)
          (relativeCompletedFiltration μ ℱ) μ ∧
        d.LocalBracketInverseOnStops hT μ ℱ L σ W ∧
        d.LocalBracketInverseOnStops hT μ ℱ R σ B := by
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
  
  obtain ⟨hWBrown,hBBrown,hCorr⟩:=hN.brownian_pair hρ hρb hσ hm he
  exact ⟨σ,hσ,hm,he,W,B,hN,hWBrown,hBBrown,hCorr,
    L.inverse_integral_on_stops σ W hσ hW hLD,
    R.inverse_integral_on_stops σ B hσ hB hRD⟩

end OriginalLSVCoefficientValues
end
end LSV
