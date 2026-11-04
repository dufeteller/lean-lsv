import LSV.ScalarPrimitiveEnvelopeBudget

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- All four moments are controlled by scalar ENVELOPE moments under the
actual factor marginal. Neither primitive joint moments nor K budgets are inputs. -/
theorem scalar_envelope_conditional_budgets (p V : X × Y → ℝ) (U D : Y → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hUm : Measurable U) (hDm : Measurable D)
    (hV0 : ∀ w, 0 < V w) (hU0 : ∀ y, 0 ≤ U y) (hD0 : ∀ y, 0 ≤ D y)
    (hVU : ∀ w, V w ≤ U w.2) (hVD : ∀ w, (V w)⁻¹ ≤ D w.2)
    (hiU : Integrable (fun y => (U y)^(β*A)*(∫ x, p (x,y) ∂μ)) ν)
    (hiD : Integrable (fun y => (D y)^(β*B)*(∫ x, p (x,y) ∂μ)) ν) (q : X → ℝ) (hqm : Measurable q)
    (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q) :
    let M := Calibration.conditionalMoment (ν := ν) p V q
    let K := fun x => M x*Calibration.conditionalMoment (ν := ν) p (fun w => (V w)⁻¹) q x-1
    let R := (∫ y, (U y)^(β*A)*(∫ x, p (x,y) ∂μ) ∂ν)^(1/A)*
      (∫ y, (D y)^(β*B)*(∫ x, p (x,y) ∂μ) ∂ν)^(1/B)
    Integrable (fun w => (V w/M w.1)^β*p w) (μ.prod ν) ∧
    Integrable (fun w => ((V w/M w.1)⁻¹)^β*p w) (μ.prod ν) ∧
    (∫ w, (V w/M w.1)^β*p w ∂μ.prod ν) ≤ R ∧
    (∫ w, ((V w/M w.1)⁻¹)^β*p w ∂μ.prod ν) ≤ R ∧
    (∀ᵐ x ∂μ, 0 ≤ K x) ∧
    Integrable (fun x => q x*(1+K x)^β) μ ∧
    Integrable (fun x => q x*(K x)^β) μ ∧
    (∫ x, q x*(1+K x)^β ∂μ) ≤ R ∧
    (∫ x, q x*(K x)^β ∂μ) ≤ R := by
  have he := scalar_primitive_envelope_budget p V U D β A B hβ hAB hp hp0
    hpm hVm hUm hDm hV0 hU0 hD0 hVU hVD hiU hiD
  have hr := integrated_calibrated_ratio_budget p V q β A B hβ hAB hp hp0
    hpm hVm hqm hV0 hq0 hm he.1 he.2.1
  have hk := integrated_conditional_defect_budget p V q β A B hβ hAB hp hp0
    hpm hVm hqm hV0 hq0 hm he.1 he.2.1
  exact ⟨hr.1,hr.2.1,hr.2.2.1.trans he.2.2,hr.2.2.2.trans he.2.2,
    hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1.trans he.2.2,hk.2.2.2.2.trans he.2.2⟩
end
end LSV
