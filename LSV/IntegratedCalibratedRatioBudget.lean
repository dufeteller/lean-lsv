import LSV.PrimitiveVarianceHolderBudget
import LSV.ConditionalWeightedRatioMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- A nonnegative fibre bound supplies product integrability before Fubini. -/
theorem integrable_product_of_nonnegative_fibre_bound (f : X × Y → ℝ) (H : X → ℝ)
    (hfm : Measurable f) (hf0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ f w)
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (hH : Integrable H μ) (hb : ∀ᵐ x ∂μ, (∫ y, f (x,y) ∂ν) ≤ H x) :
    Integrable f (μ.prod ν) ∧ (∫ w, f w ∂μ.prod ν) ≤ ∫ x, H x ∂μ := by
  have hnorm : (fun x => ∫ y, ‖f (x,y)‖ ∂ν) =ᵐ[μ] (fun x => ∫ y, f (x,y) ∂ν) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf0] with x hx
    exact integral_congr_ae (hx.mono (fun y hy => by simp [Real.norm_eq_abs,abs_of_nonneg hy]))
  have hn : Integrable (fun x => ∫ y, ‖f (x,y)‖ ∂ν) μ := by
    apply hH.mono' hfm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hnorm,hb] with x he hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),he]
    exact hx
  have hf := (integrable_prod_iff hfm.aestronglyMeasurable).mpr ⟨hi,hn⟩
  refine ⟨hf,?_⟩
  rw [integral_prod _ hf]
  exact integral_mono_ae hf.integral_prod_left hH hb

/-- Integrated moments of BOTH calibrated ratios, from exactly the primitive
beta*A and beta*B powers. No conditional budget or lower moment is assumed. -/
theorem integrated_calibrated_ratio_budget (p V : X × Y → ℝ) (q : X → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV0 : ∀ w, 0 < V w) (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (hiPlus : Integrable (fun w => (V w)^(β*A)*p w) (μ.prod ν))
    (hiMinus : Integrable (fun w => ((V w)⁻¹)^(β*B)*p w) (μ.prod ν)) :
    let M := Calibration.conditionalMoment (ν := ν) p V q
    let R := (∫ w, (V w)^(β*A)*p w ∂μ.prod ν)^(1/A)*
      (∫ w, ((V w)⁻¹)^(β*B)*p w ∂μ.prod ν)^(1/B)
    Integrable (fun w => (V w/M w.1)^β*p w) (μ.prod ν) ∧
    Integrable (fun w => ((V w/M w.1)⁻¹)^β*p w) (μ.prod ν) ∧
    (∫ w, (V w/M w.1)^β*p w ∂μ.prod ν) ≤ R ∧
    (∫ w, ((V w/M w.1)⁻¹)^β*p w ∂μ.prod ν) ≤ R := by
  let M := Calibration.conditionalMoment (ν := ν) p V q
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
  have hfibre : ∀ᵐ x ∂μ,
      Integrable (fun y => (V (x,y)/M x)^β*p (x,y)) ν ∧
      Integrable (fun y => ((V (x,y)/M x)⁻¹)^β*p (x,y)) ν ∧
      (∫ y, (V (x,y)/M x)^β*p (x,y) ∂ν) ≤ H x ∧
      (∫ y, ((V (x,y)/M x)⁻¹)^β*p (x,y) ∂ν) ≤ H x := by
    filter_upwards [hp.prod_right_ae,hiV.prod_right_ae,hip.prod_right_ae,him.prod_right_ae,
      Measure.ae_ae_of_ae_prod hp0,hq0,hm] with x hpi hvi hpli hmni hpx hqx hmass
    exact conditional_weighted_ratio_moments ν (fun y => p (x,y)) (fun y => V (x,y))
      (q x) β hqx hβ hpi hpx hmass (fun y => hV0 (x,y)) hvi hpli hmni
  have hMm : Measurable M := conditionalMoment_measurable p V q hpm hVm hqm
  have hM0 : ∀ᵐ x ∂μ, 0 ≤ M x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hp0,hq0] with x hpx hqx
    exact div_nonneg (integral_nonneg_of_ae (hpx.mono (fun y hy => mul_nonneg (hV0 (x,y)).le hy))) hqx.le
  have hratio0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ V w/M w.1 := by
    exact (Measure.quasiMeasurePreserving_fst.ae hM0).mono (fun w hw => div_nonneg (hV0 w).le hw)
  have hpRatio0 := (hratio0.and hp0).mono (fun w hw => mul_nonneg (Real.rpow_nonneg hw.1 β) hw.2)
  have hmRatio0 := (hratio0.and hp0).mono (fun w hw => mul_nonneg
    (Real.rpow_nonneg (inv_nonneg.mpr hw.1) β) hw.2)
  have hri := integrable_product_of_nonnegative_fibre_bound
    (fun w => (V w/M w.1)^β*p w) H
    (((hVm.div (hMm.comp measurable_fst)).pow_const β).mul hpm) hpRatio0
    (hfibre.mono (fun _ h => h.1)) hh.1 (hfibre.mono (fun _ h => h.2.2.1))
  have hmi := integrable_product_of_nonnegative_fibre_bound
    (fun w => ((V w/M w.1)⁻¹)^β*p w) H
    (((hVm.div (hMm.comp measurable_fst)).inv.pow_const β).mul hpm) hmRatio0
    (hfibre.mono (fun _ h => h.2.1)) hh.1 (hfibre.mono (fun _ h => h.2.2.2))
  exact ⟨hri.1,hmi.1,hri.2.trans hh.2,hmi.2.trans hh.2⟩
end
end LSV
