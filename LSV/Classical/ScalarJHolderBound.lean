import LSV.WeightedHolderBudgets
import LSV.Classical.ActualEntropyJLimit

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The price multiplier has only quadratic score growth.  Its constant
uses the ellipticity and first spatial derivative bound, not a scalar
positive lower density bound. -/
theorem scalar_price_multiplier_quadratic_bound (a ax s lo hi D : ℝ)
    (hlo : 0<lo) (ha : lo≤a) (hb : a≤hi) (hD : |ax|≤D) :
    (ax+a+a*s)^2/a ≤ (3*(D^2+hi^2)/lo)*(1+s^2) := by
  have hap : 0<a := hlo.trans_le ha
  have hhi : 0≤hi := hap.le.trans hb
  have hDn : 0≤D := (abs_nonneg ax).trans hD
  have hax : ax^2≤D^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ax) hDn).mpr hD
  have haa : a^2≤hi^2 := (sq_le_sq₀ hap.le hhi).mpr hb
  have htri : (ax+a+a*s)^2≤3*(ax^2+a^2+(a*s)^2) := by
    nlinarith [sq_nonneg (ax-a),sq_nonneg (ax-a*s),sq_nonneg (a-a*s)]
  have hnum : (ax+a+a*s)^2≤3*(D^2+hi^2)*(1+s^2) := by
    nlinarith [mul_le_mul_of_nonneg_right haa (sq_nonneg s),
      mul_nonneg (sq_nonneg D) (sq_nonneg s)]
  calc
    _ ≤ (3*(D^2+hi^2)*(1+s^2))/a := (div_le_div_iff_of_pos_right hap).mpr hnum
    _ ≤ (3*(D^2+hi^2)*(1+s^2))/lo := div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (by positivity)) hlo ha
    _ = _ := by ring

/-- Weighted Cauchy--Schwarz from the second defect moment and the fourth
score moment.  Product integrability is proved, not assumed. -/
theorem scalar_J_holder_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q K s : Ω→ℝ) (hq : Measurable q) (hK : Measurable K) (hs : Measurable s)
    (hq0 : ∀ᵐ x ∂μ, 0≤q x) (hK0 : ∀ᵐ x ∂μ,0≤K x)
    (hiq : Integrable q μ) (hmass : ∫ x,q x ∂μ=1)
    (hiK : Integrable (fun x=>q x*(K x)^2) μ)
    (his : Integrable (fun x=>q x*(s x)^4) μ) :
    Integrable (fun x=>q x*(K x*(1+(s x)^2))) μ ∧
    (∫ x,q x*(K x*(1+(s x)^2)) ∂μ)≤
      (∫ x,q x*(K x)^2 ∂μ)^(1/(2:ℝ))*
        (2*(1+∫ x,q x*(s x)^4 ∂μ))^(1/(2:ℝ)) := by
  have hH : Measurable (fun x=>1+(s x)^2) := measurable_const.add (hs.pow_const 2)
  have hH0 : ∀ᵐ x ∂μ,0≤1+(s x)^2 := ae_of_all _ (fun x=>by positivity)
  have hd : ∀ᵐ x ∂μ, ‖q x*(1+(s x)^2)^2‖≤2*(q x+q x*(s x)^4) := by
    filter_upwards [hq0] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx (sq_nonneg _))]
    have hh : (1+(s x)^2)^2≤2*(1+(s x)^4) := by nlinarith [sq_nonneg ((s x)^2-1)]
    nlinarith [mul_le_mul_of_nonneg_left hh hx]
  have hiH : Integrable (fun x=>q x*(1+(s x)^2)^2) μ :=
    ((hiq.add his).const_mul 2).mono' (hq.mul (hH.pow_const 2)).aestronglyMeasurable hd
  have hboundH : (∫ x,q x*(1+(s x)^2)^2 ∂μ)≤2*(1+∫ x,q x*(s x)^4 ∂μ) := by
    have hh := integral_mono_ae hiH ((hiq.add his).const_mul 2)
      (hd.mono (fun x hx =>(le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Pi.add_apply] using hx)))
    change (∫ x,q x*(1+(s x)^2)^2 ∂μ)≤∫ x,2*(q x+q x*(s x)^4) ∂μ at hh
    simpa only [integral_const_mul,integral_add hiq his,hmass] using hh
  have hab : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hh := weighted_holder_integral_bound q K (fun x=>1+(s x)^2) 2 2 hab
    hq hK hH hq0 hK0 hH0 (by simpa only [Real.rpow_two] using hiK)
    (by simpa only [Real.rpow_two] using hiH)
  simp only [Real.rpow_two] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (integral_nonneg_of_ae (hq0.mono (fun x hx=>mul_nonneg hx (sq_nonneg _))))
    hboundH (by norm_num)) (Real.rpow_nonneg
      (integral_nonneg_of_ae (hq0.mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))) _)

end
end LSV
