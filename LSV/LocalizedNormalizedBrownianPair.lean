import LSV.LocalizedLevyCharacterization
import LSV.LocalizedNormalizedTrueMartingales

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual reciprocal-root integrals are Brownian motions relative to
the same completed filtration. Their product has the actual integral of rho
as compensator. No joint Gaussianity is asserted for a random correlation. -/
theorem NormalizedLocalPairOnStops.brownian_pair
    {d:OriginalLSVCoefficientValues} {hT:0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    {L R:d.PositiveLocalBracketDriver hT μ ℱ} {ρ:Icc (0:ℝ) d.T→Ω→ℝ}
    {σ:ℕ→Ω→Icc (0:ℝ) d.T} {W B:Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (h:d.NormalizedLocalPairOnStops hT μ ℱ L R ρ σ W B)
    (hρ:IsStronglyProgressive ℱ ρ) (hρb:∀t ω,|ρ t ω|≤1)
    (hσ:∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hm:∀ᵐω∂μ,Monotone (σ · ω))
    (he:∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) :
    let 𝒢:=relativeCompletedFiltration μ ℱ
    FiniteHorizonBrownian d.T hT.le μ 𝒢 (fun t ω=>W ω t) ∧
    FiniteHorizonBrownian d.T hT.le μ 𝒢 (fun t ω=>B ω t) ∧
    Martingale (fun t ω=>W ω t*B ω t-
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω) 𝒢 μ := by
  obtain ⟨hWM,hBM,-,-,hWQ,hBQ,hC⟩:=h.true_martingales hρ hρb hσ hm he
  exact ⟨d.finiteHorizonBrownian_of_continuous_unit_clock hT μ _ _ hWM
      (fun ω=>(W ω).continuous) h.left_integral.initial_zero hWQ,
    d.finiteHorizonBrownian_of_continuous_unit_clock hT μ _ _ hBM
      (fun ω=>(B ω).continuous) h.right_integral.initial_zero hBQ,hC⟩

/-- Brownian reconstruction from the same two given local martingale
conductors and their actual positive bracket densities. The normalizing
integrals, common stopping times, Gaussian laws and independence from the
whole past are all constructed, with no uniform lower ellipticity bound. -/
theorem local_drivers_exists_normalized_brownian_pair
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
            (relativeCompletedFiltration μ ℱ) μ := by
  obtain ⟨σ,hσ,hm,he,W,B,hWB⟩:=d.local_drivers_exists_normalized_pair hT μ ℱ L R C ρ hCc hC0 hρ hρb hCe hC
  exact ⟨σ,hσ,hm,he,W,B,hWB,hWB.brownian_pair hρ hρb hσ hm he⟩

end OriginalLSVCoefficientValues
end
end LSV
