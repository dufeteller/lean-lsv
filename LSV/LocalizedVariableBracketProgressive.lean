import LSV.LocalizedVariableBracketConstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Bounded stochastic integration from progressive measurability alone. All
adapted step processes, terminal integrals and convergence are constructed. -/
theorem exists_uniformGridBracketDensityItoIntegral_of_progressive
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) :
    ∃J : Icc (0:ℝ) d.T→Ω→ℝ,Martingale J ℱ μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ (d.progressiveRealExtension hT.le U) J := by
  apply d.exists_uniformGridBracketDensityItoIntegral_of_step_energy hT μ ℱ W hW θ hθm hθi hθn hQ hW2
    (d.predictablePastAverage hT.le U) (fun _=>C) (fun _=>hC)
    (d.predictablePastAverage_adapted hT.le ℱ U hU)
    (d.predictablePastAverage_bound hT U C hC hb)
    (d.progressiveRealExtension hT.le U)
    (d.progressiveRealExtension_measurable hT.le ℱ U hU) C (fun s ω=>hb _ ω)
  exact d.predictablePastAverage_variableBracket_energy_tendsto hT μ ℱ U hU C hC hb θ hθm hθi


end OriginalLSVCoefficientValues
end
end LSV
