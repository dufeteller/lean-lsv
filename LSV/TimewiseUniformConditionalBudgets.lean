import LSV.TimewiseConditionalBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {T X Y : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
    {τ : Measure T} {μ : Measure X} {ν : Measure Y}
    [SFinite τ] [SFinite μ] [SFinite ν]

/-- A uniform primitive M3 budget gives the SAME bound for all four
conditional moments. The time measure may be restricted away from zero. -/
theorem timewise_uniform_conditional_budgets (p V : T × (X × Y) → ℝ) (q : T × X → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (τ.prod (μ.prod ν)))
    (hp0 : ∀ᵐ w ∂τ.prod (μ.prod ν), 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV0 : ∀ w, 0 < V w) (hq0 : ∀ᵐ tx ∂τ.prod μ, 0 < q tx)
    (hm : (fun tx => ∫ y, p (tx.1,(tx.2,y)) ∂ν) =ᵐ[τ.prod μ] q)
    (hiPlus : Integrable (fun w => (V w)^(β*A)*p w) (τ.prod (μ.prod ν)))
    (hiMinus : Integrable (fun w => ((V w)⁻¹)^(β*B)*p w) (τ.prod (μ.prod ν))) (C : ℝ)
    (hR : ∀ᵐ t ∂τ,
      (∫ z, (V (t,z))^(β*A)*p (t,z) ∂μ.prod ν)^(1/A)*
      (∫ z, ((V (t,z))⁻¹)^(β*B)*p (t,z) ∂μ.prod ν)^(1/B) ≤ C) :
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
      (∫ z, (W z/M z.1)^β*P z ∂μ.prod ν) ≤ C ∧
      (∫ z, ((W z/M z.1)⁻¹)^β*P z ∂μ.prod ν) ≤ C ∧
      (∀ᵐ x ∂μ, 0 ≤ K x) ∧
      Integrable (fun x => Q x*(1+K x)^β) μ ∧
      Integrable (fun x => Q x*(K x)^β) μ ∧
      (∫ x, Q x*(1+K x)^β ∂μ) ≤ C ∧
      (∫ x, Q x*(K x)^β ∂μ) ≤ C := by
  have ht := timewise_conditional_budgets p V q β A B hβ hAB hp hp0 hpm hVm hqm hV0 hq0 hm hiPlus hiMinus
  filter_upwards [ht,hR] with t hx hb
  dsimp only at hx ⊢
  exact ⟨hx.1,hx.2.1,hx.2.2.1.trans hb,hx.2.2.2.1.trans hb,
    hx.2.2.2.2.1,hx.2.2.2.2.2.1,hx.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.1.trans hb,hx.2.2.2.2.2.2.2.2.trans hb⟩
end
end LSV
