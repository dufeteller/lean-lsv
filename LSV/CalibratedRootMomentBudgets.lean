import LSV.CalibratedRootDissipation

open MeasureTheory Filter Set
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The FL² source follows from exactly the conditional w^h and primitive
L^(2h') moments used in the book. No square moment of w is substituted
when the admissible h is close to one (positive/singular factor cases). -/
theorem calibrated_log_source_from_holder
    (p w F L : Ω → ℝ) (h k : ℝ) (hh : h.HolderConjugate k)
    (hp0 : ∀ᵐ z ∂μ, 0 ≤ p z) (hw0 : ∀ᵐ z ∂μ, 0 ≤ w z)
    (hcal : F =ᵐ[μ] (fun z => p z*w z))
    (hFm : AEStronglyMeasurable F μ) (hLm : AEStronglyMeasurable L μ)
    (hwh : Integrable (fun z => p z*(w z)^h) μ)
    (hLk : Integrable (fun z => p z*|L z|^(2*k)) μ) :
    Integrable (fun z => F z*(L z)^2) μ := by
  apply ((hwh.div_const h).add (hLk.div_const k)).mono' (hFm.mul (hLm.pow 2))
  filter_upwards [hp0,hw0,hcal] with z hpz hwz hFz
  have hY := Real.young_inequality_of_nonneg hwz (sq_nonneg (L z)) hh
  have he : ((L z)^2)^k = |L z|^(2*k) := by
    calc
      ((L z)^2)^k = (|L z|^2)^k := by rw [sq_abs]
      _ = (|L z|^(2 : ℝ))^k := by rw [Real.rpow_two]
      _ = |L z|^(2*k) := (Real.rpow_mul (abs_nonneg _) 2 k).symm
  rw [he] at hY
  change |F z*(L z)^2| ≤ p z*(w z)^h/h+p z*|L z|^(2*k)/k
  rw [abs_of_nonneg (by rw [hFz]; positivity : 0 ≤ F z*(L z)^2)]
  calc
    F z*(L z)^2 = p z*(w z*(L z)^2) := by rw [hFz]; ring
    _ ≤ p z*((w z)^h/h+|L z|^(2*k)/k) := mul_le_mul_of_nonneg_left hY hpz
    _ = p z*(w z)^h/h+p z*|L z|^(2*k)/k := by ring

/-- End of the weak calibrated-root dissipation argument using the ACTUAL
flux constructed from p. Only original density/marginal identities,
primitive moment budgets and a finite variational energy are inputs.
No weak p derivative, M derivative, inverse-M Sobolev regularity or
uniform positive variance/conditional-moment lower bound is introduced. -/
theorem actual_calibrated_root_from_moment_budgets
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
          (1/2 : ℝ)*calibratedRootShift (actualCalibratedFlux p V q) L q S z*
          (actualCalibratedFlux p V q z)^(1/2 : ℝ))^2 =
        a z.1*(D z-calibratedRootShift (actualCalibratedFlux p V q) L q S z*
          actualCalibratedFlux p V q z)^2/actualCalibratedFlux p V q z) := by
  obtain ⟨hFi,hFmass,hF0⟩ := actual_calibrated_flux_integrable p V q hp hp0 hV0 hVp hm hq
  have hMpos := actual_conditional_moment_positive p V q hp hp0 hV0 hVp hm hq
  have hMposLift : ∀ᵐ z : ℝ × ℝ ∂volume, 0 < actualConditionalMoment p V q z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hMpos
  have hw0 : ∀ᵐ z ∂volume, 0 ≤ V z/actualConditionalMoment p V q z.1 := by
    filter_upwards [hV0,hMposLift] with z hv hmz
    exact div_nonneg hv.le hmz.le
  have hcal : actualCalibratedFlux p V q =ᵐ[volume]
      (fun z => p z*(V z/actualConditionalMoment p V q z.1)) := by
    exact ae_of_all _ (fun z => by dsimp [actualCalibratedFlux]; ring)
  have hFL2 := calibrated_log_source_from_holder p (fun z => V z/actualConditionalMoment p V q z.1)
    (actualCalibratedFlux p V q) L h k hh hp0 hw0 hcal hFi.aestronglyMeasurable hLm hwh hLk
  exact calibrated_root_dissipation_identification (actualCalibratedFlux p V q) L q S a aMin
    hFi hF0 hFmass hq hLm hSm hS2 hFL2 ha hmin haMin hb
end
end LSV
