import LSV.ConditionalCalibratedRatioMoments
import LSV.WeightedHolderBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Both directions are derived from the density p/q, not postulated. -/
theorem normalizedDensity_integrable_iff_weighted (p : Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (f : Ω → ℝ) :
    Integrable f (normalizedDensityMeasure ν p q) ↔ Integrable (fun y => f y*p y) ν := by
  have hh := weightedDensity_integrable_iff (μ := ν) (fun y => p y/q) f
    (hp.aestronglyMeasurable.aemeasurable.div_const q)
    (hp0.mono (fun _ h => div_nonneg h hq.le))
  change Integrable f (normalizedDensityMeasure ν p q) ↔ _ at hh
  constructor
  · intro hi
    have hw := (hh.mp hi).mul_const q
    apply hw.congr
    exact ae_of_all _ (fun y => by field_simp)
  · exact normalizedDensity_integrable_of_weighted ν p q hq hp hp0 f

/-- The fibre integrals needed for Fubini, with the original conditional
beta-moment product as majorant. -/
theorem conditional_weighted_ratio_moments (p V : Ω → ℝ) (q β : ℝ)
    (hq : 0 < q) (hβ : 1 ≤ β) (hp : Integrable p ν)
    (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (hm : (∫ y, p y ∂ν)=q)
    (hV0 : ∀ y, 0 < V y) (hVp : Integrable (fun y => V y*p y) ν)
    (hplus : Integrable (fun y => (V y)^β*p y) ν)
    (hminus : Integrable (fun y => ((V y)⁻¹)^β*p y) ν) :
    Integrable (fun y => (V y/((∫ z, V z*p z ∂ν)/q))^β*p y) ν ∧
    Integrable (fun y => ((V y/((∫ z, V z*p z ∂ν)/q))⁻¹)^β*p y) ν ∧
    (∫ y, (V y/((∫ z, V z*p z ∂ν)/q))^β*p y ∂ν) ≤
      q*(((∫ y, (V y)^β*p y ∂ν)/q)*((∫ y, ((V y)⁻¹)^β*p y ∂ν)/q)) ∧
    (∫ y, ((V y/((∫ z, V z*p z ∂ν)/q))⁻¹)^β*p y ∂ν) ≤
      q*(((∫ y, (V y)^β*p y ∂ν)/q)*((∫ y, ((V y)⁻¹)^β*p y ∂ν)/q)) := by
  obtain ⟨hi, hj, hb, hc⟩ := conditional_calibrated_ratio_moments ν p V q β
    hq hβ hp hp0 hm hV0 hVp hplus hminus
  have hii := (normalizedDensity_integrable_iff_weighted ν p q hq hp hp0 _).mp hi
  have hji := (normalizedDensity_integrable_iff_weighted ν p q hq hp hp0 _).mp hj
  rw [normalizedDensity_integral ν p q hq hp hp0] at hb hc
  exact ⟨hii,hji,(div_le_iff₀ hq).mp hb |>.trans_eq (mul_comm _ _),
    (div_le_iff₀ hq).mp hc |>.trans_eq (mul_comm _ _)⟩
end
end LSV
