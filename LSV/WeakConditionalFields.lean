import LSV.SmoothWeakDerivative
import LSV.NonlinearSources

open MeasureTheory Set
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {κ : Measure X} {ν : Measure Y} [SFinite κ] [SFinite ν]

/-- The scalar score's second moment supplies its first moment. Thus the
conditional lifting step does not add a score integrability assumption. -/
theorem integrable_weighted_score_of_square {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (q S : Z → ℝ) (hq : Integrable q μ)
    (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x) (hS : AEStronglyMeasurable S μ)
    (hqS2 : Integrable (fun x => q x*(S x)^2) μ) :
    Integrable (fun x => q x*S x) μ := by
  apply (hq.add hqS2).mono' (hq.aestronglyMeasurable.mul hS)
  filter_upwards [hq0] with x hx
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, Pi.add_apply]
  have hs : |S x| ≤ 1+(S x)^2 := by nlinarith [sq_abs (S x), sq_nonneg (|S x|-1)]
  nlinarith [mul_le_mul_of_nonneg_left hs hx]

/-- Lift an x-field through a nonnegative density using its actual marginal.
This derives joint integrability rather than assuming a bounded scalar field. -/
theorem integrable_conditional_lift (F : X × Y → ℝ) (q S : X → ℝ)
    (hF : Integrable F (κ.prod ν)) (hF0 : ∀ᵐ z ∂κ.prod ν, 0 ≤ F z)
    (hm : ∀ᵐ x ∂κ, (∫ y, F (x,y) ∂ν) = q x)
    (hS : AEStronglyMeasurable S κ) (hqS : Integrable (fun x => q x*S x) κ) :
    Integrable (fun z => S z.1*F z) (κ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun z => S z.1*F z) (κ.prod ν) :=
    hS.comp_fst.mul hF.aestronglyMeasurable
  apply (integrable_prod_iff hmeas).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [hF.prod_right_ae] with x hx
    exact hx.const_mul (S x)
  · apply hqS.abs.congr
    filter_upwards [hm, (MeasureTheory.Measure.ae_ae_of_ae_prod hF0)] with x hx hp
    have hq0 : 0 ≤ q x := by rw [← hx]; exact integral_nonneg_of_ae hp
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have he : (∫ y, |S x| * |F (x,y)| ∂ν) = |S x| * q x := by
      rw [integral_const_mul]
      congr 1
      rw [← hx]
      apply integral_congr_ae
      exact hp.mono (fun y hy => abs_of_nonneg hy)
    rw [he]
    ring

/-- The conditional logarithmic derivative mean is its actual integral.
Its weighted marginal is integrable even when the mean itself is unbounded. -/
theorem integrable_conditional_mean (F L : X × Y → ℝ) (q : X → ℝ)
    (hF : Integrable F (κ.prod ν)) (hF0 : ∀ᵐ z ∂κ.prod ν, 0 ≤ F z)
    (hm : ∀ᵐ x ∂κ, (∫ y, F (x,y) ∂ν) = q x)
    (hq : ∀ᵐ x ∂κ, q x ≠ 0) (hqm : AEStronglyMeasurable q κ)
    (hFL : Integrable (fun z => F z*L z) (κ.prod ν)) :
    Integrable (fun z => ((∫ y, F (z.1,y)*L (z.1,y) ∂ν)/q z.1)*F z) (κ.prod ν) := by
  let N := fun x => ∫ y, F (x,y)*L (x,y) ∂ν
  have hN : Integrable N κ := hFL.integral_prod_left
  have hmean := ae_real_div hN.aestronglyMeasurable hqm
  have hi : Integrable (fun x => q x*(N x/q x)) κ := by
    apply hN.congr
    filter_upwards [hq] with x hx
    field_simp
  exact integrable_conditional_lift F q (fun x => N x/q x) hF hF0 hm hmean hi

/-- In the calibrated-root formula the shift is S+L-n, not S+m.
All three terms are integrable from the scalar score and the actual FL moment;
no derivative of the unknown limiting density enters this construction. -/
theorem calibrated_shift_integrable (F L : X × Y → ℝ) (q S : X → ℝ)
    (hF : Integrable F (κ.prod ν)) (hF0 : ∀ᵐ z ∂κ.prod ν, 0 ≤ F z)
    (hm : ∀ᵐ x ∂κ, (∫ y, F (x,y) ∂ν) = q x)
    (hq : ∀ᵐ x ∂κ, q x ≠ 0) (hqm : AEStronglyMeasurable q κ)
    (hS : AEStronglyMeasurable S κ) (hqS : Integrable (fun x => q x*S x) κ)
    (hFL : Integrable (fun z => F z*L z) (κ.prod ν)) :
    Integrable (fun z => (S z.1+L z-(∫ y, F (z.1,y)*L (z.1,y) ∂ν)/q z.1)*F z)
      (κ.prod ν) := by
  have h1 := integrable_conditional_lift F q S hF hF0 hm hS hqS
  have h2 : Integrable (fun z => L z*F z) (κ.prod ν) := by
    simpa only [mul_comm] using hFL
  have h3 := integrable_conditional_mean F L q hF hF0 hm hq hqm hFL
  convert (h1.add h2).sub h3 using 1
  ext z
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Exact calibration, with the weighted factor moment appearing explicitly.
This elementary fiber identity remains valid without any density lower bound. -/
theorem calibrated_fiber_mass (p V : Y → ℝ) (Q : ℝ)
    (hVp : Integrable (fun y => V y*p y) ν)
    (hA : (∫ y, V y*p y ∂ν) ≠ 0) :
    (∫ y, V y*p y*Q/(∫ z, V z*p z ∂ν) ∂ν) = Q := by
  rw [integral_div, integral_mul_const]
  field_simp

/-- The n-field of the calibrated density equals the raw V_x moment
ratio. All quantities are actual integrals; no spatial derivative of M is
postulated. V may be unbounded, provided the displayed moment is integrable. -/
theorem calibrated_fiber_log_mean (p V Vx : Y → ℝ) (Q : ℝ)
    (hV : ∀ y, V y ≠ 0) (hQ : Q ≠ 0)
    (hA : (∫ y, V y*p y ∂ν) ≠ 0) :
    (∫ y, (V y*p y*Q/(∫ z, V z*p z ∂ν))*(Vx y/V y) ∂ν)/Q =
      (∫ y, Vx y*p y ∂ν)/(∫ z, V z*p z ∂ν) := by
  have he : (fun y => (V y*p y*Q/(∫ z, V z*p z ∂ν))*(Vx y/V y)) =
      (fun y => (Vx y*p y)*Q/(∫ z, V z*p z ∂ν)) := by
    ext y
    field_simp [hV y]
    <;> ring
  rw [he, integral_div, integral_mul_const]
  field_simp
  <;> ring

/-- The m-field can also be recovered from the actual weak density derivative.
The zero-set derivative property prevents illicit division by a vanishing p. -/
theorem calibrated_fiber_score_mean (p V D : Y → ℝ) (Q S : ℝ)
    (hQ : Q ≠ 0) (hA : (∫ y, V y*p y ∂ν) ≠ 0)
    (hzero : ∀ y, p y = 0 → D y = 0)
    (hVD : Integrable (fun y => V y*D y) ν)
    (hVp : Integrable (fun y => V y*p y) ν) :
    (∫ y, (V y*p y*Q/(∫ z, V z*p z ∂ν))*(D y/p y-S) ∂ν)/Q =
      (∫ y, V y*D y ∂ν)/(∫ z, V z*p z ∂ν)-S := by
  have he : (fun y => (V y*p y*Q/(∫ z, V z*p z ∂ν))*(D y/p y-S)) =
      (fun y => ((V y*D y)-S*(V y*p y))*Q/(∫ z, V z*p z ∂ν)) := by
    ext y
    by_cases hz : p y = 0
    · simp [hz,hzero y hz]
    · field_simp [hz]
      <;> ring
  rw [he, integral_div, integral_mul_const, integral_sub hVD (hVp.const_mul S), integral_const_mul]
  field_simp
  <;> ring

/-- The inverse price coefficient is integrable using precisely the uniform
lower bound on a already imposed by (H1), without a lower bound on F. -/
theorem integrable_inverse_price_weight {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (F a : Z → ℝ) (aMin : ℝ)
    (hF : Integrable F μ) (ha : AEStronglyMeasurable a μ)
    (hmin : 0 < aMin) (hb : ∀ᵐ z ∂μ, aMin ≤ a z) :
    Integrable (fun z => F z/a z) μ := by
  apply (hF.abs.const_mul (1/aMin)).mono' (ae_real_div hF.aestronglyMeasurable ha)
  filter_upwards [hb] with z hz
  have haz : 0 < a z := hmin.trans_le hz
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos haz]
  have hh := div_le_div_of_nonneg_left (abs_nonneg (F z)) hmin hz
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hh
end
end LSV
