import LSV.WeakConditionalFields

open MeasureTheory Set
namespace LSV
noncomputable section

/-- The conditional field n is the actual weighted moment of L, not an
independently prescribed centering parameter. -/
def weakConditionalMean (F L : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y, F (x,y)*L (x,y))/q x

def calibratedRootShift (F L : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  S z.1+L z-weakConditionalMean F L q z.1

/-- Price dissipation in the calibrated-density formulation. The shift
integrability required by the abstract weak-derivative theorem is DERIVED
from calibration, the scalar score moment, and the FL moment. In particular
no weak derivative, m, or differentiability of the conditional mean is assumed. -/
theorem calibrated_price_weak_dissipation
    (F L : (ℝ × ℝ) → ℝ) (q S a : ℝ → ℝ) (aMin : ℝ)
    (hF : Integrable F volume) (hF0 : ∀ᵐ z ∂volume, 0 ≤ F z)
    (hm : ∀ᵐ x ∂volume, (∫ y, F (x,y)) = q x)
    (hq : ∀ᵐ x ∂volume, q x ≠ 0)
    (hS : AEStronglyMeasurable S volume) (hqS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hFL : Integrable (fun z => F z*L z) volume)
    (ha : AEStronglyMeasurable a volume) (hmin : 0 < aMin)
    (haMin : ∀ x, aMin ≤ a x)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ z, F z*smoothShiftedTestDerivative (1,0) (calibratedRootShift F L q S) φ z)-
        (∫ z, (F z/a z.1)*(φ z)^2)))) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      Integrable (fun z => a z.1*(D z-calibratedRootShift F L q S z*F z)^2/F z) volume ∧
      (∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
        -(∫ z, F z*smoothTestDerivative (1,0) φ z)) ∧
      (∫ z, a z.1*(D z-calibratedRootShift F L q S z*F z)^2/F z) =
        sSup (Set.range (fun φ : smoothCompactTests =>
          -2*(∫ z, F z*smoothShiftedTestDerivative (1,0) (calibratedRootShift F L q S) φ z)-
            (∫ z, (F z/a z.1)*(φ z)^2))) := by
  have hqi : Integrable q volume := hF.integral_prod_left.congr hm
  have hq0 : ∀ᵐ x ∂volume, 0 ≤ q x := by
    filter_upwards [hm,MeasureTheory.Measure.ae_ae_of_ae_prod hF0] with x hx hy
    rw [← hx]
    exact integral_nonneg_of_ae hy
  have hqS := integrable_weighted_score_of_square volume q S hqi hq0 hS hqS2
  have hRp : Integrable (fun z => calibratedRootShift F L q S z*F z) volume :=
    calibrated_shift_integrable F L q S hF hF0 hm hq hqi.aestronglyMeasurable hS hqS hFL
  have hci := integrable_inverse_price_weight volume F (fun z => a z.1) aMin hF
    ha.comp_fst hmin (ae_of_all _ (fun z => haMin z.1))
  have hc0 : ∀ᵐ z ∂volume, 0 ≤ F z/a z.1 := by
    filter_upwards [hF0] with z hz
    exact div_nonneg hz (hmin.trans_le (haMin z.1)).le
  obtain ⟨D,hDi,hDe,hD,he⟩ := centered_weak_derivative_identification F
    (fun z => F z/a z.1) (calibratedRootShift F L q S) hF hci hc0 hRp (1,0) hb
  have heq : (fun z => (D z-calibratedRootShift F L q S z*F z)^2/(F z/a z.1)) =
      (fun z => a z.1*(D z-calibratedRootShift F L q S z*F z)^2/F z) := by
    funext z
    rw [div_div_eq_mul_div, mul_comm]
  exact ⟨D,hDi,heq ▸ hDe,hD,by rw [← heq]; exact he⟩

/-- Factor dissipation uses the book's available moment ∫p η⁻²; it does
not require a uniform lower bound on η. The limiting density may vanish. -/
theorem factor_weak_dissipation
    (p η : (ℝ × ℝ) → ℝ) (hp : Integrable p volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hweight : Integrable (fun z => p z/(η z)^2) volume)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ z, p z*smoothTestDerivative (0,1) φ z)-
        (∫ z, (p z/(η z)^2)*(φ z)^2)))) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      Integrable (fun z => (η z)^2*(D z)^2/p z) volume ∧
      (∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
        -(∫ z, p z*smoothTestDerivative (0,1) φ z)) ∧
      (∀ z, p z = 0 → D z = 0) ∧
      (∫ z, (η z)^2*(D z)^2/p z) = sSup (Set.range (fun φ : smoothCompactTests =>
        -2*(∫ z, p z*smoothTestDerivative (0,1) φ z)-
          (∫ z, (p z/(η z)^2)*(φ z)^2))) := by
  have hc0 : ∀ᵐ z ∂volume, 0 ≤ p z/(η z)^2 := by
    filter_upwards [hp0] with z hz
    exact div_nonneg hz (sq_nonneg _)
  obtain ⟨D,hDi,hDe,hD,hzero,he⟩ := smooth_distributional_fisher_identification p
    (fun z => p z/(η z)^2) hp hweight hc0 (0,1) hb
  have heq : (fun z => (D z)^2/(p z/(η z)^2)) =
      (fun z => (η z)^2*(D z)^2/p z) := by
    funext z
    rw [div_div_eq_mul_div, mul_comm]
  exact ⟨D,hDi,heq ▸ hDe,hD,fun z hz => hzero z (by simp [hz]),by rw [← heq]; exact he⟩
end
end LSV
