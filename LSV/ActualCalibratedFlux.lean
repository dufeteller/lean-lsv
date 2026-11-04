import LSV.ConditionalMomentWeakDerivative

open MeasureTheory Filter Set
namespace LSV
noncomputable section

def actualCalibratedFlux (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  V z*p z/actualConditionalMoment p V q z.1

/-- Positivity, finite L1 mass and the marginal identity of the ACTUAL
calibrated flux are derived together. No global bound on V or 1/M is used,
and integrability of the calibrated flux is not a premise. -/
theorem actual_calibrated_flux_integrable
    (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x) :
    Integrable (actualCalibratedFlux p V q) volume ∧
      ((fun x => ∫ y, actualCalibratedFlux p V q (x,y)) =ᵐ[volume] q) ∧
      (∀ᵐ z ∂volume, 0 ≤ actualCalibratedFlux p V q z) := by
  have hqi : Integrable q volume := hp.integral_prod_left.congr hm
  have hAi : Integrable (varianceMoment p V) volume := hVp.integral_prod_left
  have hMm := ae_real_div hAi.aestronglyMeasurable hqi.aestronglyMeasurable
  have hFm : AEStronglyMeasurable (actualCalibratedFlux p V q) volume :=
    ae_real_div hVp.aestronglyMeasurable hMm.comp_fst
  have hMpos := actual_conditional_moment_positive p V q hp hp0 hV0 hVp hm hq
  have hMposLift : ∀ᵐ z : ℝ × ℝ ∂volume, 0 < actualConditionalMoment p V q z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hMpos
  have hF0 : ∀ᵐ z ∂volume, 0 ≤ actualCalibratedFlux p V q z := by
    filter_upwards [hp0,hV0,hMposLift] with z hpz hvz hMz
    exact div_nonneg (mul_nonneg hvz.le hpz) hMz.le
  have hfiber : ∀ᵐ x ∂volume, Integrable (fun y => actualCalibratedFlux p V q (x,y)) volume := by
    filter_upwards [hVp.prod_right_ae] with x hx
    exact hx.div_const (actualConditionalMoment p V q x)
  have hmass : (fun x => ∫ y, actualCalibratedFlux p V q (x,y)) =ᵐ[volume] q := by
    filter_upwards [hq,hMpos] with x hx hMx
    have hqn : q x ≠ 0 := ne_of_gt hx
    have hAn : varianceMoment p V x ≠ 0 := by
      intro h0
      simp only [actualConditionalMoment,h0,zero_div] at hMx
      linarith
    change (∫ y, V (x,y)*p (x,y)/actualConditionalMoment p V q x)=q x
    rw [integral_div]
    change varianceMoment p V x/(varianceMoment p V x/q x)=q x
    field_simp
  have hnorm : (fun x => ∫ y, ‖actualCalibratedFlux p V q (x,y)‖) =ᵐ[volume] q := by
    filter_upwards [hmass,Measure.ae_ae_of_ae_prod hF0] with x hx h0
    change (∫ y, ‖actualCalibratedFlux p V q (x,y)‖)=q x
    rw [← hx]
    apply integral_congr_ae
    exact h0.mono (fun y hy => by simp only [Real.norm_eq_abs,abs_of_nonneg hy])
  have hnormi : Integrable (fun x => ∫ y, ‖actualCalibratedFlux p V q (x,y)‖) volume :=
    hqi.congr hnorm.symm
  have hFi : Integrable (actualCalibratedFlux p V q) volume :=
    (integrable_prod_iff hFm).mpr ⟨hfiber,hnormi⟩
  exact ⟨hFi,hmass,hF0⟩

/-- The calibrated flux has the SAME total mass as the prescribed marginal,
proved by genuine Fubini after its integrability has been established. -/
theorem actual_calibrated_flux_mass
    (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x) :
    (∫ z, actualCalibratedFlux p V q z) = ∫ x, q x := by
  obtain ⟨hFi,hFm,-⟩ := actual_calibrated_flux_integrable p V q hp hp0 hV0 hVp hm hq
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod _ hFi]
  exact integral_congr_ae hFm
end
end LSV
