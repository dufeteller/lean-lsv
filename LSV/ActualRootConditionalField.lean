import LSV.ActualWeakScoreFields

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- Identification of n from the ACTUAL calibrated flux. Neither VD nor
V²p occurs. Even global integrability of V L p is unnecessary: its fiber
integral is related by multiplication by the finite scalar M. -/
theorem actual_calibrated_log_mean_ae
    (p V L : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x) :
    weakConditionalMean (actualCalibratedFlux p V q) L q =ᵐ[volume]
      actualVarianceLogMean p V (fun z => V z*L z) := by
  have hM := actual_conditional_moment_positive p V q hp hp0 hV hVp hm hq
  filter_upwards [hq,hM] with x hqx hMx
  have hqn := ne_of_gt hqx
  have hMn := ne_of_gt hMx
  have he : (fun y => actualCalibratedFlux p V q (x,y)*L (x,y)) =
      (fun y => ((V (x,y)*L (x,y))*p (x,y))/actualConditionalMoment p V q x) := by
    ext y
    dsimp [actualCalibratedFlux]
    ring
  dsimp [weakConditionalMean]
  rw [he,integral_div]
  dsimp [actualVarianceLogMean,actualConditionalMoment,varianceMoment] at *
  field_simp [hqn]
  <;> ring

/-- The centered root shift uses precisely the raw n of the SAME density,
not an independent conditional field supplied as a hypothesis. -/
theorem actual_calibrated_root_shift_ae
    (p V L : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x) :
    calibratedRootShift (actualCalibratedFlux p V q) L q S =ᵐ[volume]
      (fun z => S z.1+L z-actualVarianceLogMean p V (fun z => V z*L z) z.1) := by
  have hn := actual_calibrated_log_mean_ae p V L q hp hp0 hV hVp hm hq
  have hnl : ∀ᵐ z : ℝ × ℝ ∂volume,
      weakConditionalMean (actualCalibratedFlux p V q) L q z.1 =
        actualVarianceLogMean p V (fun t => V t*L t) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hn
  filter_upwards [hnl] with z hz
  exact congrArg (fun n : ℝ => S z.1+L z-n) hz
/-- The general variational root connection with the ACTUAL raw conditional
field n identified. No VD, V²p, weak M derivative or weak inverse-M
derivative is an input. The approximation must still provide the displayed
finite dual-energy bound and moment budgets. -/
theorem actual_calibrated_root_with_identified_conditional_field
    (p V L : (ℝ × ℝ) → ℝ) (q S a : ℝ → ℝ) (aMin h k : ℝ)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hLm : AEStronglyMeasurable L volume) (hSm : AEStronglyMeasurable S volume)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hh : h.HolderConjugate k)
    (hwh : Integrable (fun z => p z*(V z/actualConditionalMoment p V q z.1)^h) volume)
    (hLk : Integrable (fun z => p z*|L z|^(2*k)) volume)
    (ha : AEStronglyMeasurable a volume) (hmin : 0 < aMin) (haMin : ∀ x, aMin ≤ a x)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ z, actualCalibratedFlux p V q z*smoothShiftedTestDerivative (1,0)
        (calibratedRootShift (actualCalibratedFlux p V q) L q S) φ z)-
      (∫ z, (actualCalibratedFlux p V q z/a z.1)*(φ z)^2)))) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      HasWeakDirectionalDerivative (actualCalibratedFlux p V q) D (1,0) ∧
      MemLp (fun z => (actualCalibratedFlux p V q z)^(1/2 : ℝ)) 2 volume ∧
      MemLp (fun z => rootGradient (1/2) (actualCalibratedFlux p V q z) (D z)) 2 volume ∧
      HasWeakDirectionalDerivative (fun z => (actualCalibratedFlux p V q z)^(1/2 : ℝ))
        (fun z => rootGradient (1/2) (actualCalibratedFlux p V q z) (D z)) (1,0) ∧
      (∀ᵐ z ∂volume, 4*a z.1*(rootGradient (1/2) (actualCalibratedFlux p V q z) (D z)-
          (1/2 : ℝ)*(S z.1+L z-actualVarianceLogMean p V (fun t => V t*L t) z.1)*
          (actualCalibratedFlux p V q z)^(1/2 : ℝ))^2 =
        a z.1*(D z-(S z.1+L z-actualVarianceLogMean p V (fun t => V t*L t) z.1)*
          actualCalibratedFlux p V q z)^2/actualCalibratedFlux p V q z) := by
  obtain ⟨D,hDi,hDw,hroot,hgrad,hchain,henergy⟩ := actual_calibrated_root_from_moment_budgets
    p V L q S a aMin h k hp hp0 hV0 hVp hm hq hLm hSm hS2 hh hwh hLk ha hmin haMin hb
  have hshift := actual_calibrated_root_shift_ae p V L q S hp hp0 hV0 hVp hm hq
  refine ⟨D,hDi,hDw,hroot,hgrad,hchain,?_⟩
  filter_upwards [henergy,hshift] with z he hz
  simpa only [hz] using he
end
end LSV
