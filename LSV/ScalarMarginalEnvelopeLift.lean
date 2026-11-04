import LSV.TimewiseConditionalBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- A factor-only moment under the ACTUAL factor marginal gives joint
weighted integrability, before Fubini is used for the exact equality. -/
theorem scalar_marginal_envelope_lift (p : X × Y → ℝ) (F : Y → ℝ)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hFm : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    (hi : Integrable (fun y => F y*(∫ x, p (x,y) ∂μ)) ν) :
    Integrable (fun w => F w.2*p w) (μ.prod ν) ∧
    (∫ w, F w.2*p w ∂μ.prod ν)=(∫ y, F y*(∫ x, p (x,y) ∂μ) ∂ν) := by
  have hm : Measurable (fun w : X × Y => F w.2*p w) :=
    (hFm.comp measurable_snd).mul hpm
  have hnorm : (fun y => ∫ x, ‖F y*p (x,y)‖ ∂μ) =ᵐ[ν]
      (fun y => F y*(∫ x, p (x,y) ∂μ)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hp0)] with y hy
    calc
      (∫ x, ‖F y*p (x,y)‖ ∂μ)=(∫ x, F y*p (x,y) ∂μ) :=
        integral_congr_ae (hy.mono (fun x hx => by
          change 0 ≤ p (x,y) at hx
          change ‖F y*p (x,y)‖=F y*p (x,y)
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hF0 y) hx)]))
      _=F y*(∫ x, p (x,y) ∂μ) := integral_const_mul _ _
  have hfi : Integrable (fun w => F w.2*p w) (μ.prod ν) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    exact ⟨hp.prod_left_ae.mono (fun y hy => hy.const_mul (F y)),hi.congr hnorm.symm⟩
  refine ⟨hfi,?_⟩
  rw [integral_prod_symm _ hfi]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change (∫ x, F y*p (x,y) ∂μ)=F y*(∫ x, p (x,y) ∂μ)
    exact integral_const_mul _ _)

/-- Raising an actual variance envelope keeps the same exponent and constant. -/
theorem weighted_power_envelope_bound (p V : X × Y → ℝ) (U : Y → ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V)
    (hV0 : ∀ w, 0 ≤ V w) (hVU : ∀ w, V w ≤ U w.2)
    (hiU : Integrable (fun w => (U w.2)^s*p w) (μ.prod ν)) :
    Integrable (fun w => (V w)^s*p w) (μ.prod ν) ∧
    (∫ w, (V w)^s*p w ∂μ.prod ν) ≤ ∫ w, (U w.2)^s*p w ∂μ.prod ν := by
  have hb : ∀ᵐ w ∂μ.prod ν, (V w)^s*p w ≤ (U w.2)^s*p w :=
    hp0.mono (fun w hw => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hV0 w) (hVU w) hs) hw)
  have hi : Integrable (fun w => (V w)^s*p w) (μ.prod ν) := by
    apply hiU.mono' ((hVm.pow_const s).mul hpm).aestronglyMeasurable
    filter_upwards [hp0,hb] with w hw hwb
    change |(V w)^s*p w| ≤ (U w.2)^s*p w
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hV0 w) s) hw)]
    exact hwb
  exact ⟨hi,integral_mono_ae hi hiU hb⟩
end
end LSV
