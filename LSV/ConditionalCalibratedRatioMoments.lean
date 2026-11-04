import LSV.ProbabilityCalibratedRatioMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Calibrated-ratio estimates for the conditional probability ACTUALLY
constructed from p/q, with exactly the primitive beta moments. -/
theorem conditional_calibrated_ratio_moments (p V : Ω → ℝ) (q β : ℝ) (hq : 0 < q) (hβ : 1 ≤ β)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (hm : (∫ y, p y ∂ν)=q)
    (hV0 : ∀ y, 0 < V y) (hVp : Integrable (fun y => V y*p y) ν)
    (hplus : Integrable (fun y => (V y)^β*p y) ν)
    (hminus : Integrable (fun y => ((V y)⁻¹)^β*p y) ν) :
    Integrable (fun y => (V y/((∫ z, V z*p z ∂ν)/q))^β) (normalizedDensityMeasure ν p q) ∧
    Integrable (fun y => ((V y/((∫ z, V z*p z ∂ν)/q))⁻¹)^β) (normalizedDensityMeasure ν p q) ∧
    (∫ y, (V y/((∫ z, V z*p z ∂ν)/q))^β ∂normalizedDensityMeasure ν p q) ≤
      ((∫ y, (V y)^β*p y ∂ν)/q)*((∫ y, ((V y)⁻¹)^β*p y ∂ν)/q) ∧
    (∫ y, ((V y/((∫ z, V z*p z ∂ν)/q))⁻¹)^β ∂normalizedDensityMeasure ν p q) ≤
      ((∫ y, (V y)^β*p y ∂ν)/q)*((∫ y, ((V y)⁻¹)^β*p y ∂ν)/q) := by
  let μ := normalizedDensityMeasure ν p q
  letI : IsProbabilityMeasure μ := normalizedDensity_probability ν p q hq hp hp0 hm
  have hv := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 V hVp
  have hpi := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => (V y)^β) hplus
  have hmi := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => ((V y)⁻¹)^β) hminus
  have hj := probability_calibrated_ratio_moments (μ := μ) V β hβ (ae_of_all μ hV0) hv hpi hmi
  rw [normalizedDensity_integral ν p q hq hp hp0 V,
    normalizedDensity_integral ν p q hq hp hp0 (fun y => (V y)^β),
    normalizedDensity_integral ν p q hq hp hp0 (fun y => ((V y)⁻¹)^β)] at hj
  exact hj
end
end LSV
