import LSV.ProbabilityCalibratedRatioMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The defect K=E[V]E[1/V]-1 is nonnegative and its shifted beta power
is bounded by the same primitive beta moments. -/
theorem probability_conditional_defect_moments (V : Ω → ℝ) (β : ℝ) (hβ : 1 ≤ β)
    (hV0 : ∀ᵐ y ∂μ, 0 < V y) (hiV : Integrable V μ)
    (hiPlus : Integrable (fun y => (V y)^β) μ)
    (hiMinus : Integrable (fun y => ((V y)⁻¹)^β) μ) :
    let K := (∫ y, V y ∂μ)*(∫ y, (V y)⁻¹ ∂μ)-1
    0 ≤ K ∧
    (1+K)^β ≤ (∫ y, (V y)^β ∂μ)*(∫ y, ((V y)⁻¹)^β ∂μ) ∧
    K^β ≤ (∫ y, (V y)^β ∂μ)*(∫ y, ((V y)⁻¹)^β ∂μ) := by
  let M := ∫ y, V y ∂μ
  let N := ∫ y, (V y)⁻¹ ∂μ
  have hM : 0 < M := probability_positive_mean V hiV hV0
  have hiInv := probability_integrable_of_power (fun y => (V y)⁻¹) β hβ
    hiV.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
    (hV0.mono (fun _ h => inv_nonneg.mpr h.le)) hiMinus
  have hN : 0 ≤ N := integral_nonneg_of_ae (hV0.mono (fun _ h => inv_nonneg.mpr h.le))
  have hprod : 1 ≤ M*N := by
    have hh := mul_le_mul_of_nonneg_left (probability_inverse_mean_le V hiV hV0 hiInv) hM.le
    change M*M⁻¹ ≤ M*N at hh
    simpa only [mul_inv_cancel₀ hM.ne'] using hh
  have hK : 0 ≤ M*N-1 := by linarith
  have hMp := probability_mean_power_le V β hβ (hV0.mono (fun _ h => h.le)) hiV hiPlus
  have hNp := probability_mean_power_le (fun y => (V y)⁻¹) β hβ
    (hV0.mono (fun _ h => inv_nonneg.mpr h.le)) hiInv hiMinus
  have hb : (M*N)^β ≤ (∫ y, (V y)^β ∂μ)*(∫ y, ((V y)⁻¹)^β ∂μ) := by
    rw [Real.mul_rpow hM.le hN]
    exact mul_le_mul hMp hNp (Real.rpow_nonneg hN β)
      (integral_nonneg_of_ae (hV0.mono (fun _ h => Real.rpow_nonneg h.le β)))
  have hs : 1+(M*N-1)=M*N := by ring
  refine ⟨hK,?_,?_⟩
  · change (1+(M*N-1))^β ≤ _
    rwa [hs]
  · exact (Real.rpow_le_rpow hK (by linarith : M*N-1 ≤ M*N) (by linarith)).trans hb
end
end LSV
