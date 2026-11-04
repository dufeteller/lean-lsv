import LSV.ProbabilityConditionalDefectMoments
import LSV.ConditionalWeightedRatioMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- The conditional defect uses the actual normalized fibre density p/q. -/
theorem conditional_defect_moments (p V : Ω → ℝ) (q β : ℝ)
    (hq : 0 < q) (hβ : 1 ≤ β) (hp : Integrable p ν)
    (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (hm : (∫ y, p y ∂ν)=q)
    (hV0 : ∀ y, 0 < V y) (hVp : Integrable (fun y => V y*p y) ν)
    (hplus : Integrable (fun y => (V y)^β*p y) ν)
    (hminus : Integrable (fun y => ((V y)⁻¹)^β*p y) ν) :
    let K := ((∫ y, V y*p y ∂ν)/q)*((∫ y, (V y)⁻¹*p y ∂ν)/q)-1
    0 ≤ K ∧
    (1+K)^β ≤ ((∫ y, (V y)^β*p y ∂ν)/q)*((∫ y, ((V y)⁻¹)^β*p y ∂ν)/q) ∧
    K^β ≤ ((∫ y, (V y)^β*p y ∂ν)/q)*((∫ y, ((V y)⁻¹)^β*p y ∂ν)/q) := by
  let μ := normalizedDensityMeasure ν p q
  letI : IsProbabilityMeasure μ := normalizedDensity_probability ν p q hq hp hp0 hm
  have hiV := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 V hVp
  have hip := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => (V y)^β) hplus
  have him := normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => ((V y)⁻¹)^β) hminus
  have hh := probability_conditional_defect_moments (μ := μ) V β hβ (ae_of_all μ hV0) hiV hip him
  dsimp only at hh
  rw [normalizedDensity_integral ν p q hq hp hp0 V,
    normalizedDensity_integral ν p q hq hp hp0 (fun y => (V y)⁻¹),
    normalizedDensity_integral ν p q hq hp hp0 (fun y => (V y)^β),
    normalizedDensity_integral ν p q hq hp hp0 (fun y => ((V y)⁻¹)^β)] at hh
  exact hh

/-- This is the same K as the centred inverse calibrated-flux definition. -/
theorem conditional_defect_inverse_flux_identity (p V : Ω → ℝ) (q : ℝ)
    (hq : 0 < q) (hV0 : ∀ y, 0 < V y) :
    let M := (∫ y, V y*p y ∂ν)/q
    ((∫ y, p y/(V y/M) ∂ν)/q)-1 =
      M*((∫ y, (V y)⁻¹*p y ∂ν)/q)-1 := by
  dsimp only
  have he : (fun y => p y/(V y/((∫ z, V z*p z ∂ν)/q)))=
      (fun y => ((∫ z, V z*p z ∂ν)/q)*((V y)⁻¹*p y)) := by
    funext y
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [he,integral_const_mul]
  ring
end
end LSV
