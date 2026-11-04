import LSV.ScalarEnvelopeConditionalBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {T X Y : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
    {τ : Measure T} {μ : Measure X} {ν : Measure Y}
    [SFinite τ] [SFinite μ] [SFinite ν]

/-- Timewise scalar-envelope budgets; no primitive joint moment input. -/
theorem timewise_scalar_envelope_budgets (p V : T × (X × Y) → ℝ) (q : T × X → ℝ) (U D : T × Y → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (τ.prod (μ.prod ν)))
    (hp0 : ∀ᵐ w ∂τ.prod (μ.prod ν), 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV0 : ∀ w, 0 < V w) (hq0 : ∀ᵐ tx ∂τ.prod μ, 0 < q tx)
    (hm : (fun tx => ∫ y, p (tx.1,(tx.2,y)) ∂ν) =ᵐ[τ.prod μ] q)
    (hUm : Measurable U) (hDm : Measurable D)
    (hU0 : ∀ w, 0 ≤ U w) (hD0 : ∀ w, 0 ≤ D w)
    (hVU : ∀ᵐ t ∂τ, ∀ z, V (t,z) ≤ U (t,z.2))
    (hVD : ∀ᵐ t ∂τ, ∀ z, (V (t,z))⁻¹ ≤ D (t,z.2))
    (hiU : ∀ᵐ t ∂τ, Integrable
      (fun y => (U (t,y))^(β*A)*(∫ x, p (t,(x,y)) ∂μ)) ν)
    (hiD : ∀ᵐ t ∂τ, Integrable
      (fun y => (D (t,y))^(β*B)*(∫ x, p (t,(x,y)) ∂μ)) ν) :
    ∀ᵐ t ∂τ,
      let P := fun z => p (t,z)
      let W := fun z => V (t,z)
      let Q := fun x => q (t,x)
      let M := Calibration.conditionalMoment (ν := ν) P W Q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ν) P (fun z => (W z)⁻¹) Q x-1
      let R := (∫ y, (U (t,y))^(β*A)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/A)*
        (∫ y, (D (t,y))^(β*B)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/B)
      Integrable (fun z => (W z/M z.1)^β*P z) (μ.prod ν) ∧
      Integrable (fun z => ((W z/M z.1)⁻¹)^β*P z) (μ.prod ν) ∧
      (∫ z, (W z/M z.1)^β*P z ∂μ.prod ν) ≤ R ∧
      (∫ z, ((W z/M z.1)⁻¹)^β*P z ∂μ.prod ν) ≤ R ∧
      (∀ᵐ x ∂μ, 0 ≤ K x) ∧
      Integrable (fun x => Q x*(1+K x)^β) μ ∧
      Integrable (fun x => Q x*(K x)^β) μ ∧
      (∫ x, Q x*(1+K x)^β ∂μ) ≤ R ∧
      (∫ x, Q x*(K x)^β ∂μ) ≤ R := by
  filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hq0,Measure.ae_ae_of_ae_prod hm,
    hVU,hVD,hiU,hiD] with t hpt hpost hqt hmt hUt hDt hiUt hiDt
  exact scalar_envelope_conditional_budgets (fun z => p (t,z)) (fun z => V (t,z))
    (fun y => U (t,y)) (fun y => D (t,y)) β A B hβ hAB hpt hpost
    (hpm.comp (measurable_const.prodMk measurable_id))
    (hVm.comp (measurable_const.prodMk measurable_id))
    (hUm.comp (measurable_const.prodMk measurable_id))
    (hDm.comp (measurable_const.prodMk measurable_id))
    (fun z => hV0 (t,z)) (fun y => hU0 (t,y)) (fun y => hD0 (t,y))
    hUt hDt hiUt hiDt (fun x => q (t,x))
    (hqm.comp (measurable_const.prodMk measurable_id)) hqt hmt
end
end LSV
