import LSV.WeakMarginalDerivative
import LSV.WeakConditionalFields

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- The mean-zero score is derived using the actual weak derivative and
its marginal. The density can vanish: p*(D/p)=D is justified by the proved
zero-set theorem, not by illicit division by p. -/
theorem weak_conditional_score_centering
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hw : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative (1,0) φ z))
    (q S : ℝ → ℝ) (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hqS : Integrable (fun x => q x*S x) volume)
    (hqweak : ∀ β : scalarCompactTests, (∫ x, (q x*S x)*β x) = -(∫ x, q x*deriv (β : ℝ → ℝ) x)) :
    ∀ᵐ x ∂volume, (∫ y, (p (x,y)/q x)*(D (x,y)/p (x,y)-S x)) = 0 := by
  have hdm := weak_marginal_score_identification p D hp hD hw q (fun x => q x*S x) hm hqS hqweak
  have hz := weak_nonnegative_derivative_zero_set p D hp hD hp0 (1,0) hw
  filter_upwards [hm,hdm,hp.prod_right_ae,hD.prod_right_ae,Measure.ae_ae_of_ae_prod hz] with x hx hdx hpi hDi hzi
  have he : (fun y => (p (x,y)/q x)*(D (x,y)/p (x,y)-S x)) =ᵐ[volume]
      (fun y => (D (x,y)-S x*p (x,y))/q x) := by
    filter_upwards [hzi] with y hy
    by_cases hpz : p (x,y)=0
    · simp [hpz,hy hpz]
    · field_simp
      <;> ring
  rw [integral_congr_ae he,integral_div,integral_sub hDi (hpi.const_mul (S x)),integral_const_mul]
  change ((∫ y, D (x,y))-S x*(∫ y, p (x,y)))/q x=0
  change (∫ y, p (x,y))=q x at hx
  change (∫ y, D (x,y))=q x*S x at hdx
  rw [hx,hdx]
  ring

/-- Almost-everywhere version of the weighted score mean. Only the actual
fiber moments occur; this remains valid for a weak density with zeros. -/
theorem calibrated_fiber_score_mean_ae
    (p V D : ℝ → ℝ) (Q S : ℝ)
    (hQ : Q ≠ 0) (hA : (∫ y, V y*p y) ≠ 0)
    (hzero : ∀ᵐ y ∂volume, p y=0 → D y=0)
    (hVD : Integrable (fun y => V y*D y) volume)
    (hVp : Integrable (fun y => V y*p y) volume) :
    (∫ y, (V y*p y*Q/(∫ z, V z*p z))*(D y/p y-S))/Q =
      (∫ y, V y*D y)/(∫ z, V z*p z)-S := by
  have he : (fun y => (V y*p y*Q/(∫ z, V z*p z))*(D y/p y-S)) =ᵐ[volume]
      (fun y => ((V y*D y)-S*(V y*p y))*Q/(∫ z, V z*p z)) := by
    filter_upwards [hzero] with y hy
    by_cases hz : p y=0
    · simp [hz,hy hz]
    · field_simp
      <;> ring
  rw [integral_congr_ae he,integral_div,integral_mul_const,integral_sub hVD (hVp.const_mul S),integral_const_mul]
  field_simp
  <;> ring

/-- Positivity of the actual variance moment is derived from positivity of V
and the positive density marginal, without a uniform lower bound on V. -/
theorem positive_variance_fiber_moment
    (p V : ℝ → ℝ) (hp : Integrable p volume)
    (hp0 : ∀ᵐ y ∂volume, 0 ≤ p y) (hV : ∀ y, 0 < V y)
    (hVp : Integrable (fun y => V y*p y) volume) (hm : 0 < ∫ y, p y) :
    0 < ∫ y, V y*p y := by
  have h0 : ∀ᵐ y ∂volume, 0 ≤ V y*p y := hp0.mono (fun y hy => mul_nonneg (hV y).le hy)
  have hn := integral_nonneg_of_ae h0
  apply lt_of_le_of_ne hn
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hVp).mp he.symm
  have hpz : p =ᵐ[volume] (fun _ => 0) := hz.mono (fun y hy => (mul_eq_zero.mp hy).resolve_left (ne_of_gt (hV y)))
  have hmass : (∫ y, p y)=0 := by rw [integral_congr_ae hpz]; simp
  linarith

/-- Weighted conditional score identification from ONE weak density and
its actual derivative. The vanishing-zero property and the positivity of
the conditional moment are conclusions. V and its moments may be unbounded. -/
theorem weak_calibrated_conditional_fields
    (p D V Vx : (ℝ × ℝ) → ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV : ∀ z, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hw : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative (1,0) φ z))
    (q S : ℝ → ℝ) (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x) :
    ∀ᵐ x ∂volume,
      0 < (∫ y, V (x,y)*p (x,y))/q x ∧
      Integrable (fun y => (V (x,y)*p (x,y)*q x/(∫ z, V (x,z)*p (x,z)))*
        (Vx (x,y)/V (x,y))) volume ∧
      ((∫ y, (V (x,y)*p (x,y)*q x/(∫ z, V (x,z)*p (x,z)))*
          (D (x,y)/p (x,y)-S x))/q x =
        (∫ y, V (x,y)*D (x,y))/(∫ y, V (x,y)*p (x,y))-S x) ∧
      ((∫ y, (V (x,y)*p (x,y)*q x/(∫ z, V (x,z)*p (x,z)))*
          (Vx (x,y)/V (x,y)))/q x =
        (∫ y, Vx (x,y)*p (x,y))/(∫ y, V (x,y)*p (x,y))) := by
  have hz := weak_nonnegative_derivative_zero_set p D hp hD hp0 (1,0) hw
  filter_upwards [hm,hq,hp.prod_right_ae,hVp.prod_right_ae,hVD.prod_right_ae,hVxp.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hz] with x hx hqx hpi hVpi hVDi hVxi hp0x hzx
  have hmass : 0 < ∫ y, p (x,y) := by
    change (∫ y, p (x,y))=q x at hx
    rw [hx]
    exact hqx
  have hA := positive_variance_fiber_moment (fun y => p (x,y)) (fun y => V (x,y))
    hpi hp0x (fun y => hV (x,y)) hVpi hmass
  refine ⟨div_pos hA hqx,?_,?_,?_⟩
  · have hi : Integrable (fun y => (Vx (x,y)*p (x,y))*q x/(∫ z, V (x,z)*p (x,z))) volume :=
      (hVxi.mul_const (q x)).div_const _
    convert hi using 1
    ext y
    have hvne := ne_of_gt (hV (x,y))
    field_simp [hvne]
    <;> ring
  · exact calibrated_fiber_score_mean_ae (fun y => p (x,y)) (fun y => V (x,y))
      (fun y => D (x,y)) (q x) (S x) (ne_of_gt hqx) (ne_of_gt hA) hzx hVDi hVpi
  · exact calibrated_fiber_log_mean (fun y => p (x,y)) (fun y => V (x,y))
      (fun y => Vx (x,y)) (q x) (fun y => ne_of_gt (hV (x,y))) (ne_of_gt hqx) (ne_of_gt hA)
end
end LSV
