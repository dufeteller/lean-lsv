import LSV.ConditionalProbabilityDensity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Conditional Jensen at ANY real beta >= 1, with the conditional law
constructed from p/q. It extends the previously verified square estimate. -/
theorem conditional_mean_power_bound (p V : Ω → ℝ) (q β : ℝ) (hq : 0 < q) (hβ : 1 ≤ β)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (hm : (∫ y, p y ∂ν)=q)
    (hV0 : ∀ y, 0 ≤ V y) (hVp : Integrable (fun y => V y*p y) ν)
    (hVβp : Integrable (fun y => (V y)^β*p y) ν) :
    q*((∫ y, V y*p y ∂ν)/q)^β ≤ ∫ y, (V y)^β*p y ∂ν := by
  let μ := normalizedDensityMeasure ν p q
  letI : IsProbabilityMeasure μ := normalizedDensity_probability ν p q hq hp hp0 hm
  have hv := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 V hVp
  have hβi := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => (V y)^β) hVβp
  have hj := probability_mean_power_le (μ := μ) V β hβ (ae_of_all μ hV0) hv hβi
  rw [normalizedDensity_integral ν p q hq hp hp0 V,
    normalizedDensity_integral ν p q hq hp hp0 (fun y => (V y)^β)] at hj
  have hh := mul_le_mul_of_nonneg_left hj hq.le
  simpa only [mul_div_cancel₀ _ (ne_of_gt hq)] using hh

/-- Inverse conditional Jensen at the SAME beta. Strict positivity is
pointwise only; no uniform positive lower bound on V or M is imposed. -/
theorem conditional_inverse_mean_power_bound (p V : Ω → ℝ) (q β : ℝ) (hq : 0 < q) (hβ : 1 ≤ β)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (hm : (∫ y, p y ∂ν)=q)
    (hV0 : ∀ y, 0 < V y) (hVp : Integrable (fun y => V y*p y) ν)
    (hVβp : Integrable (fun y => ((V y)⁻¹)^β*p y) ν) :
    q*(((∫ y, V y*p y ∂ν)/q)⁻¹)^β ≤ ∫ y, ((V y)⁻¹)^β*p y ∂ν := by
  let μ := normalizedDensityMeasure ν p q
  letI : IsProbabilityMeasure μ := normalizedDensity_probability ν p q hq hp hp0 hm
  have hv := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 V hVp
  have hβi := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => ((V y)⁻¹)^β) hVβp
  have hj := probability_inverse_mean_power_le (μ := μ) V β hβ (ae_of_all μ hV0) hv hβi
  rw [normalizedDensity_integral ν p q hq hp hp0 V,
    normalizedDensity_integral ν p q hq hp hp0 (fun y => ((V y)⁻¹)^β)] at hj
  have hh := mul_le_mul_of_nonneg_left hj hq.le
  simpa only [mul_div_cancel₀ _ (ne_of_gt hq)] using hh
end
end LSV
