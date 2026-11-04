import LSV.ConditionalHolderConnection

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- The SAME weak density determines both conditional fields. Positivity of
V is only almost everywhere, and the zero-set derivative is proved rather
than assumed. No pointwise positive joint density is introduced. -/
theorem actual_conditional_score_fields_ae
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hw : HasWeakDirectionalDerivative p D (1,0))
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x) :
    ∀ᵐ x ∂volume,
      (∫ y, actualCalibratedFlux p V q (x,y)*(D (x,y)/p (x,y)-S x))/q x =
        actualCenteredMean p D V S x ∧
      (∫ y, actualCalibratedFlux p V q (x,y)*(Vx (x,y)/V (x,y)))/q x =
        actualVarianceLogMean p V Vx x := by
  have hz := weak_nonnegative_derivative_zero_set p D hp hD hp0 (1,0) hw.2.2
  have hM := actual_conditional_moment_positive p V q hp hp0 hV hVp hm hq
  filter_upwards [hq,hM,hVp.prod_right_ae,hVD.prod_right_ae,
    Measure.ae_ae_of_ae_prod hz,Measure.ae_ae_of_ae_prod hV]
    with x hqx hMx hVpi hVDi hzx hVx
  have hqn := ne_of_gt hqx
  have hAn : varianceMoment p V x ≠ 0 := by
    intro h0
    simp only [actualConditionalMoment,h0,zero_div] at hMx
    linarith
  have heF : (fun y => actualCalibratedFlux p V q (x,y)) =
      (fun y => V (x,y)*p (x,y)*q x/(∫ t, V (x,t)*p (x,t))) := by
    ext y
    dsimp [actualCalibratedFlux,actualConditionalMoment,varianceMoment]
    field_simp [hqn]
    <;> ring
  constructor
  · simp_rw [show ∀ y, actualCalibratedFlux p V q (x,y) = V (x,y)*p (x,y)*q x/(∫ t, V (x,t)*p (x,t)) from fun y => congrFun heF y]
    exact calibrated_fiber_score_mean_ae _ _ _ _ _ hqn hAn hzx hVDi hVpi
  · have he : (fun y => actualCalibratedFlux p V q (x,y)*(Vx (x,y)/V (x,y))) =ᵐ[volume]
        (fun y => (Vx (x,y)*p (x,y))*q x/varianceMoment p V x) := by
      filter_upwards [hVx] with y hy
      dsimp [actualCalibratedFlux,actualConditionalMoment]
      field_simp [hqn,ne_of_gt hy]
      <;> ring
    rw [integral_congr_ae he,integral_div,integral_mul_const]
    dsimp [actualVarianceLogMean]
    field_simp [hqn]
    <;> ring

/-- The weak centered score identity and its quadratic energy include p=0.
It uses the actual derivative's zero-set property, not formal cancellation
of a possibly vanishing density. -/
theorem actual_centered_flux_score_energy_ae
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (a : (ℝ × ℝ) → ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hw : HasWeakDirectionalDerivative p D (1,0))
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x) :
    ∀ᵐ z ∂volume,
      actualFluxDerivative p D V Vx q S z-
        (S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z =
        actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1) ∧
      a z*(actualFluxDerivative p D V Vx q S z-
        (S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z)^2/
          actualCalibratedFlux p V q z =
        a z*actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1)^2 := by
  have hz := weak_nonnegative_derivative_zero_set p D hp hD hp0 (1,0) hw.2.2
  have hM := actual_conditional_moment_positive p V q hp hp0 hV hVp hm hq
  have hMl : ∀ᵐ z : ℝ × ℝ ∂volume, 0 < actualConditionalMoment p V q z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hM
  filter_upwards [hz,hV,hMl] with z hzero hv hmz
  have hvn := ne_of_gt hv
  have hmn := ne_of_gt hmz
  have he := actual_calibrated_centered_derivative p D V Vx q S z hvn hmn
  have he' : actualFluxDerivative p D V Vx q S z-
        (S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z =
        actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1) := by
    rw [he]
    by_cases hpz : p z=0
    · simp [actualCalibratedFlux,hpz,hzero hpz]
    · dsimp [actualCalibratedFlux]
      field_simp [hpz]
      <;> ring
  refine ⟨he',?_⟩
  rw [he']
  by_cases hfz : actualCalibratedFlux p V q z=0
  · simp [hfz]
  · field_simp [hfz]
    <;> ring
end
end LSV
