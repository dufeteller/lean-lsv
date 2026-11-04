import LSV.ConditionalPowerMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

theorem continuous_weight_actual_density_integrable (L : S.StrongDensityLimit)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Integrable (fun w => F w*L.density w)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  obtain ⟨K,hK,hb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  exact (supported_cylinder_product_bound g.T g.initial.Lx g.initial.Ly K hK F hF hb
    L.density (L1.integrable_coeFn L.density) L.support).1

/-- Uniform-budget-ready integral estimate: the actual conditional M moment
is controlled by the SAME primitive V moment, with constant one. -/
theorem actual_conditional_mean_power_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : ℝ) (hβ : 1 ≤ β) :
    Integrable (fun tx => g.q tx*(g.limitConditionalMoment L.density tx)^β)
      (activePriceMeasure g.T g.initial.Lx) ∧
    (∫ tx, g.q tx*(g.limitConditionalMoment L.density tx)^β ∂activePriceMeasure g.T g.initial.Lx) ≤
      ∫ w, (g.limitAssociatedVariance w)^β*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
  let μ := activePriceMeasure g.T g.initial.Lx
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  let P := g.limitAssociatedDensity L.density
  let V := g.limitAssociatedVariance
  have hiP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly L.density (L1.integrable_coeFn L.density)
  have hiV := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.continuous_weight_actual_density_integrable L g.timeV hg.V.continuous)
  have hpow := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.continuous_weight_actual_density_integrable L (fun w => (g.timeV w)^β)
      (hg.V.continuous.rpow_const (fun _ => Or.inr (by linarith))))
  have hp0 := active_cylinder_ae g.T g.initial.Lx g.initial.Ly (fun w => 0 ≤ L.density w) L.nonnegative
  have hm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hq := g.active_q_positive
  have hb : ∀ᵐ tx ∂μ, g.q tx*(g.limitConditionalMoment L.density tx)^β ≤
      ∫ y, (V (tx,y))^β*P (tx,y) ∂ν := by
    filter_upwards [hiP.prod_right_ae,hiV.prod_right_ae,hpow.prod_right_ae,
      Measure.ae_ae_of_ae_prod hp0,hm,hq] with tx hpi hvi hpowi hpos hmass hqt
    exact conditional_mean_power_bound ν (fun y => P (tx,y)) (fun y => V (tx,y))
      (g.q tx) β hqt hβ hpi hpos hmass (fun y => ((g.coeff tx.1).pV (tx.2,y)).le) hvi hpowi
  have hmeas : AEStronglyMeasurable (fun tx => g.q tx*(g.limitConditionalMoment L.density tx)^β) μ :=
    g.smooth_q.continuous.aestronglyMeasurable.mul
      ((S.limitConditionalMoment_measurable hg L).pow_const β).aestronglyMeasurable
  have hMpos := S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have hi : Integrable (fun tx => g.q tx*(g.limitConditionalMoment L.density tx)^β) μ := by
    apply hpow.integral_prod_left.mono' hmeas
    filter_upwards [hb,hq,hMpos] with tx ht hqt hMt
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hqt.le (Real.rpow_nonneg hMt.le β))]
    exact ht
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi hpow.integral_prod_left hb
  rw [← integral_prod _ hpow] at hh
  exact hh
/-- Uniform-budget-ready integral estimate: the actual conditional M moment
is controlled by the SAME primitive V moment, with constant one. -/
theorem actual_conditional_inverse_mean_power_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : ℝ) (hβ : 1 ≤ β) :
    Integrable (fun tx => g.q tx*((g.limitConditionalMoment L.density tx)⁻¹)^β)
      (activePriceMeasure g.T g.initial.Lx) ∧
    (∫ tx, g.q tx*((g.limitConditionalMoment L.density tx)⁻¹)^β ∂activePriceMeasure g.T g.initial.Lx) ≤
      ∫ w, ((g.limitAssociatedVariance w)⁻¹)^β*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
  let μ := activePriceMeasure g.T g.initial.Lx
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  let P := g.limitAssociatedDensity L.density
  let V := g.limitAssociatedVariance
  have hiP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly L.density (L1.integrable_coeFn L.density)
  have hiV := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.continuous_weight_actual_density_integrable L g.timeV hg.V.continuous)
  have hpow := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.continuous_weight_actual_density_integrable L (fun w => ((g.timeV w)⁻¹)^β)
      ((hg.V.continuous.inv₀ (fun w => ((g.coeff w.1).pV w.2).ne')).rpow_const (fun _ => Or.inr (by linarith))))
  have hp0 := active_cylinder_ae g.T g.initial.Lx g.initial.Ly (fun w => 0 ≤ L.density w) L.nonnegative
  have hm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hq := g.active_q_positive
  have hb : ∀ᵐ tx ∂μ, g.q tx*((g.limitConditionalMoment L.density tx)⁻¹)^β ≤
      ∫ y, ((V (tx,y))⁻¹)^β*P (tx,y) ∂ν := by
    filter_upwards [hiP.prod_right_ae,hiV.prod_right_ae,hpow.prod_right_ae,
      Measure.ae_ae_of_ae_prod hp0,hm,hq] with tx hpi hvi hpowi hpos hmass hqt
    exact conditional_inverse_mean_power_bound ν (fun y => P (tx,y)) (fun y => V (tx,y))
      (g.q tx) β hqt hβ hpi hpos hmass (fun y => (g.coeff tx.1).pV (tx.2,y)) hvi hpowi
  have hmeas : AEStronglyMeasurable (fun tx => g.q tx*((g.limitConditionalMoment L.density tx)⁻¹)^β) μ :=
    g.smooth_q.continuous.aestronglyMeasurable.mul
      ((S.limitConditionalMoment_measurable hg L).inv.pow_const β).aestronglyMeasurable
  have hMpos := S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have hi : Integrable (fun tx => g.q tx*((g.limitConditionalMoment L.density tx)⁻¹)^β) μ := by
    apply hpow.integral_prod_left.mono' hmeas
    filter_upwards [hb,hq,hMpos] with tx ht hqt hMt
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hqt.le (Real.rpow_nonneg (inv_nonneg.mpr hMt.le) β))]
    exact ht
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi hpow.integral_prod_left hb
  rw [← integral_prod _ hpow] at hh
  exact hh
end SelectedFiniteDensitySequence
end
end LSV
