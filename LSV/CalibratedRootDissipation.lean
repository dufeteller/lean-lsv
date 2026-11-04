import LSV.WeakFisherRoot

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- The calibrated shift's square moment follows from qS² and FL².
The actual conditional mean n is constructed, and its square moment is
proved by the variance argument. Neither bounded n nor a joint density
lower bound is an input. -/
theorem calibrated_shift_square_integrable
    (F L : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hF : Integrable F volume) (hF0 : ∀ᵐ z ∂volume, 0 ≤ F z)
    (hm : (fun x => ∫ y, F (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hLm : AEStronglyMeasurable L volume) (hSm : AEStronglyMeasurable S volume)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hL2 : Integrable (fun z => F z*(L z)^2) volume) :
    Integrable (fun z => F z*(calibratedRootShift F L q S z)^2) volume := by
  have hqi : Integrable q volume := hF.integral_prod_left.congr hm
  have hFL : Integrable (fun z => F z*L z) volume :=
    integrable_weighted_score_of_square volume F L hF hF0 hLm hL2
  have hLF : Integrable (fun z => L z*F z) volume := by simpa only [mul_comm] using hFL
  have hL2F : Integrable (fun z => (L z)^2*F z) volume := by simpa only [mul_comm] using hL2
  have hn2 := conditional_square_moment_integrable F L q hF hF0 hLF hL2F hm hq
  have hmean : actualConditionalMoment F L q = weakConditionalMean F L q := by
    funext x
    unfold actualConditionalMoment varianceMoment weakConditionalMean
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun y => mul_comm _ _)
  rw [hmean] at hn2
  have hnm : AEStronglyMeasurable (weakConditionalMean F L q) volume :=
    ae_real_div hFL.integral_prod_left.aestronglyMeasurable hqi.aestronglyMeasurable
  have hn2F := integrable_conditional_lift F q (fun x => (weakConditionalMean F L q x)^2)
    hF hF0 hm (hnm.pow 2) hn2
  have hS2F := integrable_conditional_lift F q (fun x => (S x)^2)
    hF hF0 hm (hSm.pow 2) hS2
  have hRm : AEStronglyMeasurable (calibratedRootShift F L q S) volume :=
    (hSm.comp_fst.add hLm).sub hnm.comp_fst
  apply (((hS2F.add hL2).add hn2F).const_mul 4).mono' (hF.aestronglyMeasurable.mul (hRm.pow 2))
  filter_upwards [hF0] with z hz
  have h1 : (S z.1+L z)^2 ≤ 2*(S z.1)^2+2*(L z)^2 := by nlinarith [sq_nonneg (S z.1-L z)]
  have h2 : (S z.1+L z-weakConditionalMean F L q z.1)^2 ≤
      2*(S z.1+L z)^2+2*(weakConditionalMean F L q z.1)^2 := by
    nlinarith [sq_nonneg (S z.1+L z+weakConditionalMean F L q z.1)]
  have hquad : (S z.1+L z-weakConditionalMean F L q z.1)^2 ≤
      4*((S z.1)^2+(L z)^2+(weakConditionalMean F L q z.1)^2) := by
    nlinarith [sq_nonneg (weakConditionalMean F L q z.1)]
  change |F z*(calibratedRootShift F L q S z)^2| ≤ _
  rw [abs_of_nonneg (mul_nonneg hz (sq_nonneg _))]
  dsimp [calibratedRootShift]
  have hh := mul_le_mul_of_nonneg_left hquad hz
  nlinarith [hh]

set_option maxHeartbeats 1400000 in
/-- Calibrated variational dissipation produces an ACTUAL weak square-root
derivative and its centered root energy. It does not require a weak
conditional-M derivative and therefore does not impose that unnecessary
regularity on the singular/positive-factor limiting model classes. -/
theorem calibrated_root_dissipation_identification
    (F L : (ℝ × ℝ) → ℝ) (q S a : ℝ → ℝ) (aMin : ℝ)
    (hF : Integrable F volume) (hF0 : ∀ᵐ z ∂volume, 0 ≤ F z)
    (hm : (fun x => ∫ y, F (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hLm : AEStronglyMeasurable L volume) (hSm : AEStronglyMeasurable S volume)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hL2 : Integrable (fun z => F z*(L z)^2) volume)
    (ha : AEStronglyMeasurable a volume) (hmin : 0 < aMin) (haMin : ∀ x, aMin ≤ a x)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ z, F z*smoothShiftedTestDerivative (1,0) (calibratedRootShift F L q S) φ z)-
        (∫ z, (F z/a z.1)*(φ z)^2)))) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      HasWeakDirectionalDerivative F D (1,0) ∧
      MemLp (fun z => (F z)^(1/2 : ℝ)) 2 volume ∧
      MemLp (fun z => rootGradient (1/2) (F z) (D z)) 2 volume ∧
      HasWeakDirectionalDerivative (fun z => (F z)^(1/2 : ℝ))
        (fun z => rootGradient (1/2) (F z) (D z)) (1,0) ∧
      (∀ᵐ z ∂volume, 4*a z.1*(rootGradient (1/2) (F z) (D z)-
          (1/2 : ℝ)*calibratedRootShift F L q S z*(F z)^(1/2 : ℝ))^2 =
        a z.1*(D z-calibratedRootShift F L q S z*F z)^2/F z) := by
  have hFL := integrable_weighted_score_of_square volume F L hF hF0 hLm hL2
  obtain ⟨D,hDi,hEi,hDw,-⟩ := calibrated_price_weak_dissipation F L q S a aMin hF hF0 hm
    (hq.mono (fun x hx => ne_of_gt hx)) hSm hS2 hFL ha hmin haMin hb
  have hR2 := calibrated_shift_square_integrable F L q S hF hF0 hm hq hLm hSm hS2 hL2
  have hEdiv := integrable_inverse_price_weight volume
    (fun z => a z.1*(D z-calibratedRootShift F L q S z*F z)^2/F z)
    (fun z => a z.1) aMin hEi ha.comp_fst hmin (ae_of_all _ (fun z => haMin z.1))
  have hE : Integrable (fun z => (D z-calibratedRootShift F L q S z*F z)^2/F z) volume := by
    apply hEdiv.congr
    exact ae_of_all _ (fun z => by
      have haz : a z.1 ≠ 0 := ne_of_gt (hmin.trans_le (haMin z.1))
      field_simp)
  obtain ⟨hroot,hgrad,hchain,-⟩ := weak_square_root_from_centered_fisher F D (calibratedRootShift F L q S)
    hF hDi hF0 (1,0) hDw hE hR2
  refine ⟨D,hDi,⟨hF.locallyIntegrable,hDi.locallyIntegrable,hDw⟩,hroot,hgrad,hchain,?_⟩
  have hz := weak_nonnegative_derivative_zero_set F D hF hDi hF0 (1,0) hDw
  filter_upwards [hF0,hz] with z h0 hzero
  exact centered_square_root_energy (F z) (D z) (calibratedRootShift F L q S z) (a z.1) h0 hzero
end
end LSV
