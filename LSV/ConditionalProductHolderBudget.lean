import LSV.IntegratedConditionalJensen

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The lower weighted moment required by conditional Jensen follows from
the SAME higher primitive moment and mass, with no extra uniform budget. -/
theorem weighted_first_integrable_from_power (p F : X × Y → ℝ) (A : ℝ) (hA : 1 ≤ A)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hFm : Measurable F) (hF0 : ∀ w, 0 ≤ F w)
    (hi : Integrable (fun w => (F w)^A*p w) (μ.prod ν)) :
    Integrable (fun w => F w*p w) (μ.prod ν) := by
  apply (hp.add hi).mono' (hFm.mul hpm).aestronglyMeasurable
  filter_upwards [hp0] with w hw
  have hb : F w ≤ 1+(F w)^A := by
    by_cases h : F w ≤ 1
    · linarith [Real.rpow_nonneg (hF0 w) A]
    · have hh := Real.self_le_rpow_of_one_le (le_of_not_ge h) hA
      linarith
  change |F w*p w| ≤ p w+(F w)^A*p w
  rw [abs_of_nonneg (mul_nonneg (hF0 w) hw)]
  nlinarith [mul_le_mul_of_nonneg_right hb hw]

/-- The global conditional-product bound with exactly the conjugate
exponents A,B. Conditional Lp bounds are conclusions of primitive Jensen. -/
theorem conditional_product_holder_budget (p F G : X × Y → ℝ) (q : X → ℝ)
    (A B : ℝ) (hAB : A.HolderConjugate B)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hFm : Measurable F) (hGm : Measurable G) (hqm : Measurable q)
    (hF0 : ∀ w, 0 ≤ F w) (hG0 : ∀ w, 0 ≤ G w) (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (hiFA : Integrable (fun w => (F w)^A*p w) (μ.prod ν))
    (hiGB : Integrable (fun w => (G w)^B*p w) (μ.prod ν)) :
    Integrable (fun x => q x*(Calibration.conditionalMoment (ν := ν) p F q x*
      Calibration.conditionalMoment (ν := ν) p G q x)) μ ∧
    (∫ x, q x*(Calibration.conditionalMoment (ν := ν) p F q x*
      Calibration.conditionalMoment (ν := ν) p G q x) ∂μ) ≤
      (∫ w, (F w)^A*p w ∂μ.prod ν)^(1/A)*(∫ w, (G w)^B*p w ∂μ.prod ν)^(1/B) := by
  have hFp := weighted_first_integrable_from_power p F A hAB.lt.le hp hp0 hpm hFm hF0 hiFA
  have hGp := weighted_first_integrable_from_power p G B hAB.symm.lt.le hp hp0 hpm hGm hG0 hiGB
  obtain ⟨hMF0,hiMF,hMF⟩ := integrated_conditional_power_bound p F q A hAB.lt.le
    hp hp0 hpm hFm hqm hF0 hq0 hm hFp hiFA
  obtain ⟨hMG0,hiMG,hMG⟩ := integrated_conditional_power_bound p G q B hAB.symm.lt.le
    hp hp0 hpm hGm hqm hG0 hq0 hm hGp hiGB
  obtain ⟨hiProd,hProd⟩ := weighted_holder_integral_bound q
    (Calibration.conditionalMoment (ν := ν) p F q) (Calibration.conditionalMoment (ν := ν) p G q)
    A B hAB hqm (conditionalMoment_measurable p F q hpm hFm hqm)
    (conditionalMoment_measurable p G q hpm hGm hqm)
    (hq0.mono (fun _ h => h.le)) hMF0 hMG0 hiMF hiMG
  have hMFint : 0 ≤ ∫ x, q x*(Calibration.conditionalMoment (ν := ν) p F q x)^A ∂μ :=
    integral_nonneg_of_ae (by
      filter_upwards [hq0,hMF0] with x hqx hfx
      exact mul_nonneg hqx.le (Real.rpow_nonneg hfx A))
  have hMGint : 0 ≤ ∫ x, q x*(Calibration.conditionalMoment (ν := ν) p G q x)^B ∂μ :=
    integral_nonneg_of_ae (by
      filter_upwards [hq0,hMG0] with x hqx hgx
      exact mul_nonneg hqx.le (Real.rpow_nonneg hgx B))
  have hFAint : 0 ≤ ∫ w, (F w)^A*p w ∂μ.prod ν :=
    integral_nonneg_of_ae (hp0.mono (fun w hw => mul_nonneg (Real.rpow_nonneg (hF0 w) A) hw))
  have hGBint : 0 ≤ ∫ w, (G w)^B*p w ∂μ.prod ν :=
    integral_nonneg_of_ae (hp0.mono (fun w hw => mul_nonneg (Real.rpow_nonneg (hG0 w) B) hw))
  have hFpow := Real.rpow_le_rpow hMFint hMF (one_div_nonneg.mpr hAB.pos.le)
  have hGpow := Real.rpow_le_rpow hMGint hMG (one_div_nonneg.mpr hAB.symm.pos.le)
  refine ⟨hiProd,hProd.trans ?_⟩
  exact mul_le_mul hFpow hGpow (Real.rpow_nonneg hMGint _) (Real.rpow_nonneg hFAint _)
end
end LSV
