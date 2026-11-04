import LSV.ActualConditionalPowerMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Both calibrated ratio powers are controlled by the product of SAME-order
primitive moments. Integrability of the ratios is derived, and no conditional
moment or lower variance bound is an input. -/
theorem probability_calibrated_ratio_moments (v : Ω → ℝ) (β : ℝ) (hβ : 1 ≤ β)
    (hp : ∀ᵐ x ∂μ, 0 < v x) (hv : Integrable v μ)
    (hplus : Integrable (fun x => (v x)^β) μ)
    (hminus : Integrable (fun x => ((v x)⁻¹)^β) μ) :
    Integrable (fun x => (v x/(∫ y, v y ∂μ))^β) μ ∧
    Integrable (fun x => ((v x/(∫ y, v y ∂μ))⁻¹)^β) μ ∧
    (∫ x, (v x/(∫ y, v y ∂μ))^β ∂μ) ≤
      (∫ x, (v x)^β ∂μ)*(∫ x, ((v x)⁻¹)^β ∂μ) ∧
    (∫ x, ((v x/(∫ y, v y ∂μ))⁻¹)^β ∂μ) ≤
      (∫ x, (v x)^β ∂μ)*(∫ x, ((v x)⁻¹)^β ∂μ) := by
  let M := ∫ y, v y ∂μ
  have hM : 0 < M := probability_positive_mean v hv hp
  have h0 := hp.mono (fun _ h => h.le)
  have heplus : (fun x => (v x/M)^β) =ᵐ[μ] (fun x => (v x)^β*(M⁻¹)^β) := by
    filter_upwards [hp] with x hx
    rw [div_eq_mul_inv,Real.mul_rpow hx.le (inv_nonneg.mpr hM.le)]
  have heminus : (fun x => ((v x/M)⁻¹)^β) =ᵐ[μ] (fun x => M^β*((v x)⁻¹)^β) := by
    filter_upwards [hp] with x hx
    rw [inv_div,div_eq_mul_inv,Real.mul_rpow hM.le (inv_nonneg.mpr hx.le)]
  have hip := (hplus.mul_const ((M⁻¹)^β)).congr heplus.symm
  have him := (hminus.const_mul (M^β)).congr heminus.symm
  have hIp : (∫ x, (v x/M)^β ∂μ)=(∫ x, (v x)^β ∂μ)*(M⁻¹)^β := by
    rw [integral_congr_ae heplus,integral_mul_const]
  have hIm : (∫ x, ((v x/M)⁻¹)^β ∂μ)=M^β*(∫ x, ((v x)⁻¹)^β ∂μ) := by
    rw [integral_congr_ae heminus,integral_const_mul]
  have hpint : 0 ≤ ∫ x, (v x)^β ∂μ := integral_nonneg_of_ae (h0.mono (fun _ h => Real.rpow_nonneg h β))
  have hmint : 0 ≤ ∫ x, ((v x)⁻¹)^β ∂μ :=
    integral_nonneg_of_ae (h0.mono (fun _ h => Real.rpow_nonneg (inv_nonneg.mpr h) β))
  have hjp := probability_mean_power_le v β hβ h0 hv hplus
  have hjm := probability_inverse_mean_power_le v β hβ hp hv hminus
  refine ⟨hip,him,?_,?_⟩
  · rw [hIp]
    exact mul_le_mul_of_nonneg_left hjm hpint
  · rw [hIm]
    exact mul_le_mul_of_nonneg_right hjp hmint
end
end LSV
