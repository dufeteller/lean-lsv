import LSV.ScalarMarginalEnvelopeLift

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Primitive moments are derived from factor-only envelopes under the
actual factor marginal. The conjugate product constant is unchanged. -/
theorem scalar_primitive_envelope_budget (p V : X × Y → ℝ) (U D : Y → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hUm : Measurable U) (hDm : Measurable D)
    (hV0 : ∀ w, 0 < V w) (hU0 : ∀ y, 0 ≤ U y) (hD0 : ∀ y, 0 ≤ D y)
    (hVU : ∀ w, V w ≤ U w.2) (hVD : ∀ w, (V w)⁻¹ ≤ D w.2)
    (hiU : Integrable (fun y => (U y)^(β*A)*(∫ x, p (x,y) ∂μ)) ν)
    (hiD : Integrable (fun y => (D y)^(β*B)*(∫ x, p (x,y) ∂μ)) ν) :
    Integrable (fun w => (V w)^(β*A)*p w) (μ.prod ν) ∧
    Integrable (fun w => ((V w)⁻¹)^(β*B)*p w) (μ.prod ν) ∧
    (∫ w, (V w)^(β*A)*p w ∂μ.prod ν)^(1/A)*
      (∫ w, ((V w)⁻¹)^(β*B)*p w ∂μ.prod ν)^(1/B) ≤
    (∫ y, (U y)^(β*A)*(∫ x, p (x,y) ∂μ) ∂ν)^(1/A)*
      (∫ y, (D y)^(β*B)*(∫ x, p (x,y) ∂μ) ∂ν)^(1/B) := by
  have hu := scalar_marginal_envelope_lift p (fun y => (U y)^(β*A)) hp hp0 hpm
    (hUm.pow_const _) (fun y => Real.rpow_nonneg (hU0 y) _) hiU
  have hd := scalar_marginal_envelope_lift p (fun y => (D y)^(β*B)) hp hp0 hpm
    (hDm.pow_const _) (fun y => Real.rpow_nonneg (hD0 y) _) hiD
  have hplus := weighted_power_envelope_bound p V U (β*A)
    (mul_nonneg (by linarith) hAB.pos.le) hp0 hpm hVm (fun w => (hV0 w).le) hVU hu.1
  have hminus := weighted_power_envelope_bound p (fun w => (V w)⁻¹) D (β*B)
    (mul_nonneg (by linarith) hAB.symm.pos.le) hp0 hpm hVm.inv
    (fun w => inv_nonneg.mpr (hV0 w).le) hVD hd.1
  have hplus0 : 0 ≤ ∫ w, (V w)^(β*A)*p w ∂μ.prod ν :=
    integral_nonneg_of_ae (hp0.mono (fun w hw => mul_nonneg (Real.rpow_nonneg (hV0 w).le _) hw))
  have hminus0 : 0 ≤ ∫ w, ((V w)⁻¹)^(β*B)*p w ∂μ.prod ν :=
    integral_nonneg_of_ae (hp0.mono (fun w hw => mul_nonneg
      (Real.rpow_nonneg (inv_nonneg.mpr (hV0 w).le) _) hw))
  have hup := Real.rpow_le_rpow hplus0 (hplus.2.trans_eq hu.2) (one_div_nonneg.mpr hAB.pos.le)
  have hdn := Real.rpow_le_rpow hminus0 (hminus.2.trans_eq hd.2) (one_div_nonneg.mpr hAB.symm.pos.le)
  refine ⟨hplus.1,hminus.1,?_⟩
  exact mul_le_mul hup hdn (Real.rpow_nonneg hminus0 _)
    (Real.rpow_nonneg (hplus0.trans (hplus.2.trans_eq hu.2)) _)
end
end LSV
