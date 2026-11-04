import LSV.ConditionalMomentWeakDerivative

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- Conditional Jensen for the square, proved by expanding the nonnegative
variance. All three moments are actual integrals; no conditional estimate
or probability kernel is assumed. -/
theorem conditional_square_bound
    (p V : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hp : Integrable p volume) (hp0 : ∀ᵐ y ∂volume, 0 ≤ p y)
    (hVp : Integrable (fun y => V y*p y) volume)
    (hV2p : Integrable (fun y => (V y)^2*p y) volume) (hm : (∫ y, p y)=q) :
    q*((∫ y, V y*p y)/q)^2 ≤ ∫ y, (V y)^2*p y := by
  let M := (∫ y, V y*p y)/q
  have hi : Integrable (fun y => p y*(V y-M)^2) volume := by
    convert (hV2p.sub (hVp.const_mul (2*M))).add (hp.const_mul (M^2)) using 1
    ext y; simp only [Pi.add_apply,Pi.sub_apply]; ring
  have hn : 0 ≤ ∫ y, p y*(V y-M)^2 := integral_nonneg_of_ae (hp0.mono (fun y hy => mul_nonneg hy (sq_nonneg _)))
  have he : (∫ y, p y*(V y-M)^2) =
      (∫ y, (V y)^2*p y)-2*M*(∫ y, V y*p y)+M^2*q := by
    have hf : (fun y => p y*(V y-M)^2) =
        (fun y => (V y)^2*p y-(2*M)*(V y*p y)+(M^2)*p y) := by ext y; ring
    rw [hf,integral_add,integral_sub,integral_const_mul,integral_const_mul,hm]
    · exact hV2p
    · exact hVp.const_mul (2*M)
    · exact hV2p.sub (hVp.const_mul (2*M))
    · exact hp.const_mul (M^2)
  have hmean : M*q=(∫ y, V y*p y) := div_mul_cancel₀ _ (ne_of_gt hq)
  rw [he] at hn
  change q*M^2 ≤ _
  rw [← hmean] at hn
  nlinarith

/-- The second moment of M is DERIVED from the primitive V²p moment.
No conditional moment is an extra assumption in the normalization proof. -/
theorem conditional_square_moment_integrable
    (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hV2p : Integrable (fun z => (V z)^2*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x) :
    Integrable (fun x => q x*(actualConditionalMoment p V q x)^2) volume := by
  have hqi : Integrable q volume := hp.integral_prod_left.congr hm
  have hAi : Integrable (varianceMoment p V) volume := hVp.integral_prod_left
  have hmeas : AEStronglyMeasurable (fun x => q x*(actualConditionalMoment p V q x)^2) volume :=
    hqi.aestronglyMeasurable.mul ((ae_real_div hAi.aestronglyMeasurable hqi.aestronglyMeasurable).pow 2)
  apply hV2p.integral_prod_left.mono' hmeas
  filter_upwards [hm,hq,hp.prod_right_ae,hVp.prod_right_ae,hV2p.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0] with x hx hqx hpi hVpi hV2pi hp0x
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hqx.le (sq_nonneg _))]
  exact conditional_square_bound (fun y => p (x,y)) (fun y => V (x,y)) (q x) hqx hpi hp0x hVpi hV2pi hx
end
end LSV
