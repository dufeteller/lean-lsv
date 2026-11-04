import LSV.IntegratedConditionalDefectBudget

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {T X Y : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
    {τ : Measure T} {μ : Measure X} {ν : Measure Y}
    [SFinite τ] [SFinite μ] [SFinite ν]

/-- Fibrewise in time: the original spatial primitive moments, not their
space-time replacements, control ratios and K at almost every time. -/
theorem timewise_conditional_budgets (p V : T × (X × Y) → ℝ) (q : T × X → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (τ.prod (μ.prod ν)))
    (hp0 : ∀ᵐ w ∂τ.prod (μ.prod ν), 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV0 : ∀ w, 0 < V w) (hq0 : ∀ᵐ tx ∂τ.prod μ, 0 < q tx)
    (hm : (fun tx => ∫ y, p (tx.1,(tx.2,y)) ∂ν) =ᵐ[τ.prod μ] q)
    (hiPlus : Integrable (fun w => (V w)^(β*A)*p w) (τ.prod (μ.prod ν)))
    (hiMinus : Integrable (fun w => ((V w)⁻¹)^(β*B)*p w) (τ.prod (μ.prod ν))) :
    ∀ᵐ t ∂τ,
      let P := fun z => p (t,z)
      let W := fun z => V (t,z)
      let Q := fun x => q (t,x)
      let M := Calibration.conditionalMoment (ν := ν) P W Q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ν) P (fun z => (W z)⁻¹) Q x-1
      let R := (∫ z, (W z)^(β*A)*P z ∂μ.prod ν)^(1/A)*
        (∫ z, ((W z)⁻¹)^(β*B)*P z ∂μ.prod ν)^(1/B)
      Integrable (fun z => (W z/M z.1)^β*P z) (μ.prod ν) ∧
      Integrable (fun z => ((W z/M z.1)⁻¹)^β*P z) (μ.prod ν) ∧
      (∫ z, (W z/M z.1)^β*P z ∂μ.prod ν) ≤ R ∧
      (∫ z, ((W z/M z.1)⁻¹)^β*P z ∂μ.prod ν) ≤ R ∧
      (∀ᵐ x ∂μ, 0 ≤ K x) ∧
      Integrable (fun x => Q x*(1+K x)^β) μ ∧
      Integrable (fun x => Q x*(K x)^β) μ ∧
      (∫ x, Q x*(1+K x)^β ∂μ) ≤ R ∧
      (∫ x, Q x*(K x)^β ∂μ) ≤ R := by
  filter_upwards [hp.prod_right_ae,hiPlus.prod_right_ae,hiMinus.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hq0,
    Measure.ae_ae_of_ae_prod hm] with t hpt hplus hminus hpost hqt hmt
  have hptm : Measurable (fun z => p (t,z)) := hpm.comp (measurable_const.prodMk measurable_id)
  have hvtm : Measurable (fun z => V (t,z)) := hVm.comp (measurable_const.prodMk measurable_id)
  have hqtm : Measurable (fun x => q (t,x)) := hqm.comp (measurable_const.prodMk measurable_id)
  have hr := integrated_calibrated_ratio_budget (fun z => p (t,z)) (fun z => V (t,z))
    (fun x => q (t,x)) β A B hβ hAB hpt hpost hptm hvtm hqtm
    (fun z => hV0 (t,z)) hqt hmt hplus hminus
  have hk := integrated_conditional_defect_budget (fun z => p (t,z)) (fun z => V (t,z))
    (fun x => q (t,x)) β A B hβ hAB hpt hpost hptm hvtm hqtm
    (fun z => hV0 (t,z)) hqt hmt hplus hminus
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,hk⟩
end
end LSV
