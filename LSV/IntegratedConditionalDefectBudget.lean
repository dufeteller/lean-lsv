import LSV.IntegratedCalibratedRatioBudget
import LSV.ConditionalDefectMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The exact M3 primitive bound controls the actual conditional defect.
No K moment is an input. -/
theorem integrated_conditional_defect_budget (p V : X × Y → ℝ) (q : X → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV0 : ∀ w, 0 < V w) (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (hiPlus : Integrable (fun w => (V w)^(β*A)*p w) (μ.prod ν))
    (hiMinus : Integrable (fun w => ((V w)⁻¹)^(β*B)*p w) (μ.prod ν)) :
    let K := fun x => Calibration.conditionalMoment (ν := ν) p V q x*
      Calibration.conditionalMoment (ν := ν) p (fun w => (V w)⁻¹) q x-1
    let R := (∫ w, (V w)^(β*A)*p w ∂μ.prod ν)^(1/A)*
      (∫ w, ((V w)⁻¹)^(β*B)*p w ∂μ.prod ν)^(1/B)
    (∀ᵐ x ∂μ, 0 ≤ K x) ∧
    Integrable (fun x => q x*(1+K x)^β) μ ∧
    Integrable (fun x => q x*(K x)^β) μ ∧
    (∫ x, q x*(1+K x)^β ∂μ) ≤ R ∧
    (∫ x, q x*(K x)^β ∂μ) ≤ R := by
  let K := fun x => Calibration.conditionalMoment (ν := ν) p V q x*
      Calibration.conditionalMoment (ν := ν) p (fun w => (V w)⁻¹) q x-1
  let H := fun x => q x*(
    Calibration.conditionalMoment (ν := ν) p (fun w => (V w)^β) q x*
    Calibration.conditionalMoment (ν := ν) p (fun w => ((V w)⁻¹)^β) q x)
  have hiPA : Integrable (fun w => ((V w)^β)^A*p w) (μ.prod ν) := by
    simpa only [← Real.rpow_mul (hV0 _).le] using hiPlus
  have hiMB : Integrable (fun w => (((V w)⁻¹)^β)^B*p w) (μ.prod ν) := by
    simpa only [← Real.rpow_mul (inv_nonneg.mpr (hV0 _).le)] using hiMinus
  have hip := weighted_first_integrable_from_power p (fun w => (V w)^β) A hAB.lt.le
    hp hp0 hpm (hVm.pow_const β) (fun w => Real.rpow_nonneg (hV0 w).le β) hiPA
  have him := weighted_first_integrable_from_power p (fun w => ((V w)⁻¹)^β) B hAB.symm.lt.le
    hp hp0 hpm (hVm.inv.pow_const β) (fun w => Real.rpow_nonneg (inv_nonneg.mpr (hV0 w).le) β) hiMB
  have hiV := weighted_first_integrable_from_power p V β hβ hp hp0 hpm hVm
    (fun w => (hV0 w).le) hip
  have hh := primitive_variance_holder_budget p V q β A B hβ hAB hp hp0 hpm hVm hqm
    hV0 hq0 hm hiPlus hiMinus
  have hfibre : ∀ᵐ x ∂μ, 0 ≤ K x ∧ q x*(1+K x)^β ≤ H x ∧ q x*(K x)^β ≤ H x := by
    filter_upwards [hp.prod_right_ae,hiV.prod_right_ae,hip.prod_right_ae,him.prod_right_ae,
      Measure.ae_ae_of_ae_prod hp0,hq0,hm] with x hpi hvi hpli hmni hpx hqx hmass
    have hk := conditional_defect_moments ν (fun y => p (x,y)) (fun y => V (x,y))
      (q x) β hqx hβ hpi hpx hmass (fun y => hV0 (x,y)) hvi hpli hmni
    exact ⟨hk.1,mul_le_mul_of_nonneg_left hk.2.1 hqx.le,
      mul_le_mul_of_nonneg_left hk.2.2 hqx.le⟩
  have hKm : Measurable K := ((conditionalMoment_measurable p V q hpm hVm hqm).mul
    (conditionalMoment_measurable p (fun w => (V w)⁻¹) q hpm hVm.inv hqm)).sub measurable_const
  have hiShift : Integrable (fun x => q x*(1+K x)^β) μ := by
    apply hh.1.mono' (hqm.mul ((measurable_const.add hKm).pow_const β)).aestronglyMeasurable
    filter_upwards [hfibre,hq0] with x hx hqx
    change |q x*(1+K x)^β| ≤ H x
    rw [abs_of_nonneg (mul_nonneg hqx.le (Real.rpow_nonneg (by linarith [hx.1]) β))]
    exact hx.2.1
  have hiK : Integrable (fun x => q x*(K x)^β) μ := by
    apply hh.1.mono' (hqm.mul (hKm.pow_const β)).aestronglyMeasurable
    filter_upwards [hfibre,hq0] with x hx hqx
    change |q x*(K x)^β| ≤ H x
    rw [abs_of_nonneg (mul_nonneg hqx.le (Real.rpow_nonneg hx.1 β))]
    exact hx.2.2
  exact ⟨hfibre.mono (fun _ h => h.1),hiShift,hiK,
    (integral_mono_ae hiShift hh.1 (hfibre.mono (fun _ h => h.2.1))).trans hh.2,
    (integral_mono_ae hiK hh.1 (hfibre.mono (fun _ h => h.2.2))).trans hh.2⟩
end
end LSV
