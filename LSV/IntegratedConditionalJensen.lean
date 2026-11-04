import LSV.WeightedHolderBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem conditionalMoment_measurable (p V : X × Y → ℝ) (q : X → ℝ)
    (hp : Measurable p) (hV : Measurable V) (hq : Measurable q) :
    Measurable (Calibration.conditionalMoment (ν := ν) p V q) :=
  ((hV.mul hp).stronglyMeasurable.integral_prod_right').measurable.div hq

/-- Integrated conditional Jensen from primitive density data. Its
conditional moment is the ACTUAL integral quotient, not an assumed random
field. The multiplier q and the exponent are preserved exactly. -/
theorem integrated_conditional_power_bound (p V : X × Y → ℝ) (q : X → ℝ) (γ : ℝ) (hγ : 1 ≤ γ)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV0 : ∀ w, 0 ≤ V w) (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (hiV : Integrable (fun w => V w*p w) (μ.prod ν))
    (hiγ : Integrable (fun w => (V w)^γ*p w) (μ.prod ν)) :
    (∀ᵐ x ∂μ, 0 ≤ Calibration.conditionalMoment (ν := ν) p V q x) ∧
    Integrable (fun x => q x*(Calibration.conditionalMoment (ν := ν) p V q x)^γ) μ ∧
    (∫ x, q x*(Calibration.conditionalMoment (ν := ν) p V q x)^γ ∂μ) ≤
      ∫ w, (V w)^γ*p w ∂μ.prod ν := by
  let M := Calibration.conditionalMoment (ν := ν) p V q
  have hM0 : ∀ᵐ x ∂μ, 0 ≤ M x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hp0,hq0] with x hpx hqx
    exact div_nonneg (integral_nonneg_of_ae (hpx.mono (fun y hy => mul_nonneg (hV0 (x,y)) hy))) hqx.le
  have hb : ∀ᵐ x ∂μ, q x*(M x)^γ ≤ ∫ y, (V (x,y))^γ*p (x,y) ∂ν := by
    filter_upwards [hp.prod_right_ae,hiV.prod_right_ae,hiγ.prod_right_ae,
      Measure.ae_ae_of_ae_prod hp0,hq0,hm] with x hpi hvi hγi hpx hqx hmass
    exact conditional_mean_power_bound ν (fun y => p (x,y)) (fun y => V (x,y))
      (q x) γ hqx hγ hpi hpx hmass (fun y => hV0 (x,y)) hvi hγi
  have hMi : AEStronglyMeasurable (fun x => q x*(M x)^γ) μ :=
    (hqm.mul ((conditionalMoment_measurable p V q hpm hVm hqm).pow_const γ)).aestronglyMeasurable
  have hi : Integrable (fun x => q x*(M x)^γ) μ := by
    apply hiγ.integral_prod_left.mono' hMi
    filter_upwards [hb,hq0,hM0] with x hx hqx hMx
    change |q x*(M x)^γ| ≤ _
    rw [abs_of_nonneg (mul_nonneg hqx.le (Real.rpow_nonneg hMx γ))]
    exact hx
  refine ⟨hM0,hi,?_⟩
  have hh := integral_mono_ae hi hiγ.integral_prod_left hb
  rw [← integral_prod _ hiγ] at hh
  exact hh
end
end LSV
