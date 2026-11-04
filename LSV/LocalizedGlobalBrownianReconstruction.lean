import LSV.LocalizedGlobalItoIntegral
import LSV.LocalizedNormalizedBrownianPair

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Global reconstruction of the two same given local conductors. Both
Brownian motions and both continuous inverse integrals are constructed.
The inverse-integral identities hold on one event of full probability for
all times in the horizon. No moment of an inverse density, no global
expected energy and no uniform lower bound are assumed. This theorem does
not construct the original conductors from a Fokker--Planck curve. -/
theorem local_drivers_exists_global_brownian_reconstruction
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
    ∃W B I J:Ω→C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t ω=>W ω t) ∧
      FiniteHorizonBrownian d.T hT.le μ (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
      Martingale (fun t ω=>W ω t*B ω t-
        d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω)
        (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ)
        (fun t ω=>W ω t) (d.progressiveRealExtension hT.le (fun t ω=>Real.sqrt (L.density t ω))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ)
        (fun t ω=>B ω t) (d.progressiveRealExtension hT.le (fun t ω=>Real.sqrt (R.density t ω))) J ∧
      (∀ᵐω∂μ,∀t,I ω t=L.driver t ω ∧ J ω t=R.driver t ω) := by
  obtain ⟨σ,hσ,hm,he,W,B,hN,hLD,hRD⟩:=
    d.local_drivers_exists_normalized_pair_with_driver_certificates hT μ ℱ L R C ρ hCc hC0 hρ hρb hCe hC
  obtain ⟨hWBrown,hBBrown,hCorr⟩:=hN.brownian_pair hρ hρb hσ hm he
  obtain ⟨I,hI,hIe⟩:=L.inverse_integrals_glue σ W hσ hm he hN.left_integral hN.left_clock hLD
  obtain ⟨J,hJ,hJe⟩:=R.inverse_integrals_glue σ B hσ hm he hN.right_integral hN.right_clock hRD
  refine ⟨W,B,I,J,hWBrown,hBBrown,hCorr,⟨σ,hσ,hm,he,hI⟩,⟨σ,hσ,hm,he,hJ⟩,?_⟩
  filter_upwards [hIe,hJe] with ω hω hω'
  exact fun t=>⟨hω t,hω' t⟩

end OriginalLSVCoefficientValues
end
end LSV
