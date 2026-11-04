import LSV.ScalarACSpatialTest

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarACSpatialTest

theorem jet_generator_norm_bound {R : ℝ} (d : ScalarACSpatialTest R)
    (a : ℝ × ℝ → ℝ) (A : ℝ) (hA : 0≤A)
    (ha : ∀ t∈Icc 0 R,∀ x,|a (t,x)|≤A) (r s) (hr : r∈Icc 0 R) (hs : s∈Icc 0 R) (x) :
    ‖a (s,x)/2*(d.jet 2 (r,x)-d.jet 1 (r,x))‖≤A*d.C := by
  calc
    _ ≤ (A/2)*(2*d.C) := by
      rw [norm_mul,norm_div,Real.norm_eq_abs,show ‖(2:ℝ)‖=2 by norm_num]
      exact mul_le_mul (div_le_div_of_nonneg_right (ha s hs x) (by norm_num))
        ((norm_sub_le _ _).trans (by linarith [(d.bound 2 r hr x).1,(d.bound 1 r hr x).1]))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem generator_time_primitive {R : ℝ} (d : ScalarACSpatialTest R) (hR : 0≤R)
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (A : ℝ) (hA : 0≤A) (hab : ∀ t∈Icc 0 R,∀ x,|a (t,x)|≤A)
    (s) (hs : s∈Icc 0 R) :
    (∫ x,a (s,x)/2*(d.jet 2 (s,x)-d.jet 1 (s,x)) ∂(q s:Measure ℝ))=
      (∫ x,a (s,x)/2*(d.jet 2 (0,x)-d.jet 1 (0,x)) ∂(q s:Measure ℝ))+
        ∫ r in 0..s,d.source a q r s := by
  let G := fun z : ℝ × ℝ=>a (s,z.2)/2*(d.rate 2 z-d.rate 1 z)
  have hG : Measurable G := ((ha.comp (measurable_const.prodMk measurable_snd)).div_const 2).mul
    ((d.rate_measurable 2).sub (d.rate_measurable 1))
  have hi (r) (hr : r∈Icc 0 R) : Integrable
      (fun x=>a (s,x)/2*(d.jet 2 (r,x)-d.jet 1 (r,x))) (q s:Measure ℝ) :=
    (integrable_const (A*d.C)).mono'
      (((ha.comp (measurable_const.prodMk measurable_id)).div_const 2).mul
        (((d.jet_measurable 2).comp (measurable_const.prodMk measurable_id)).sub
          ((d.jet_measurable 1).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      (ae_of_all _ (d.jet_generator_norm_bound a A hA hab r s hr hs))
  apply scalar_probability_primitive_pairing_add (q s) G hG _ _ (hi 0 ⟨le_rfl,hR⟩) (hi s hs)
    s (A*d.C) hs.1 (fun r hr x=>d.generator_norm_bound a A hA hab r s ⟨hr.1,hr.2.trans hs.2⟩ hs x)
  intro x
  have hri (i : Fin 3) : IntervalIntegrable (fun r=>d.rate i (r,x)) volume 0 s :=
    scalar_intervalIntegrable_of_measurable_bound _
      ((d.rate_measurable i).comp (measurable_id.prodMk measurable_const)) s d.C hs.1
      (fun r hr=>(d.bound i r ⟨hr.1,hr.2.trans hs.2⟩ x).2)
  dsimp [G]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hri 2) (hri 1),
    d.primitive 2 s hs x,d.primitive 1 s hs x]
  ring

/-- Genuine time-dependent weak testing from the compact spatial equation.
The test is only absolutely continuous in time; all temporal primitive and
Fubini steps are proved, and no time regularity of a is used. -/
theorem weak_equation {R : ℝ} (d : ScalarACSpatialTest R) (hR : 0≤R)
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (A : ℝ) (hA : 0≤A)
    (hab : ∀ t∈Icc 0 R,∀ x,|a (t,x)|≤A)
    (heq : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t∈Icc 0 R,
      (∫ x,f x ∂(q t:Measure ℝ))=(∫ x,f x ∂(q 0:Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s:Measure ℝ)) :
    (∫ x,d.jet 0 (R,x) ∂(q R:Measure ℝ))=(∫ x,d.jet 0 (0,x) ∂(q 0:Measure ℝ))+
      ∫ s in 0..R,∫ x,d.rate 0 (s,x)+a (s,x)/2*(d.jet 2 (s,x)-d.jet 1 (s,x)) ∂(q s:Measure ℝ) := by
  have h0 : (0:ℝ)∈Icc 0 R := ⟨le_rfl,hR⟩
  have hRt : R∈Icc 0 R := ⟨hR,le_rfl⟩
  let J := fun s=>∫ x,a (s,x)/2*(d.jet 2 (s,x)-d.jet 1 (s,x)) ∂(q s:Measure ℝ)
  let I := fun s=>∫ x,a (s,x)/2*(d.jet 2 (0,x)-d.jet 1 (0,x)) ∂(q s:Measure ℝ)
  let N := fun s=>∫ x,d.rate 0 (s,x) ∂(q s:Measure ℝ)
  have hmJ : Measurable J := (scalar_narrow_pairing_measurable q hq _
    ((ha.div_const 2).mul ((d.jet_measurable 2).sub (d.jet_measurable 1)))).measurable
  have hmI : Measurable I := (scalar_narrow_pairing_measurable q hq _
    ((ha.div_const 2).mul
      (((d.jet_measurable 2).comp (measurable_const.prodMk measurable_snd)).sub
        ((d.jet_measurable 1).comp (measurable_const.prodMk measurable_snd))))).measurable
  have hmN : Measurable N := (scalar_narrow_pairing_measurable q hq _ (d.rate_measurable 0)).measurable
  have hiJ : IntervalIntegrable J volume 0 R := scalar_intervalIntegrable_of_measurable_bound
    J hmJ R (A*d.C) hR (fun s hs=>by
      simpa only [J,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
        (μ:=(q s:Measure ℝ)) (ae_of_all _ (d.jet_generator_norm_bound a A hA hab s s hs hs)))
  have hiI : IntervalIntegrable I volume 0 R := scalar_intervalIntegrable_of_measurable_bound
    I hmI R (A*d.C) hR (fun s hs=>by
      simpa only [I,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
        (μ:=(q s:Measure ℝ)) (ae_of_all _ (d.jet_generator_norm_bound a A hA hab 0 s h0 hs)))
  have hiN : IntervalIntegrable N volume 0 R := scalar_intervalIntegrable_of_measurable_bound
    N hmN R d.C hR (fun s hs=>by
      simpa only [N,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
        (μ:=(q s:Measure ℝ)) (ae_of_all _ (fun x=>(d.bound 0 s hs x).2)))
  have hgen : (∫ s in 0..R,J s)-(∫ s in 0..R,I s)=
      ∫ s in 0..R,∫ r in 0..s,d.source a q r s := by
    rw [← intervalIntegral.integral_sub hiJ hiI]
    apply intervalIntegral.integral_congr
    intro s hs
    have hh := d.generator_time_primitive hR q a ha A hA hab s
      (by simpa only [uIcc_of_le hR] using hs)
    change J s=I s+_ at hh
    linarith
  have hrates := scalar_AC_primitive_pairing q hq (d.rate 0) (d.rate_measurable 0)
    (fun z=>d.source a q z.1 z.2) (d.source_measurable a ha q hq) R d.C (A*d.C) hR
    (fun r hr x=>(d.bound 0 r hr x).2)
    (fun r hr s hs=>d.source_bound a q A hA hab r s hr hs)
    (fun r hr=>d.rate_pairing_increment hR q hq a ha A hA hab heq r hr)
  have hji (s) (hs : s∈Icc 0 R) : Integrable (fun x=>d.jet 0 (s,x)) (q R:Measure ℝ) :=
    (integrable_const d.C).mono'
      ((d.jet_measurable 0).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun x=>(d.bound 0 s hs x).1))
  have hp := scalar_probability_primitive_pairing_add (q R) (d.rate 0) (d.rate_measurable 0)
    _ _ (hji 0 h0) (hji R hRt) R d.C hR (fun r hr x=>(d.bound 0 r hr x).2)
    (d.primitive 0 R hRt)
  have hinit := scalar_continuous_equation_bounded_test q hq a ha R A hA hab heq
    (fun x=>d.jet 0 (0,x)) (d.jet_smooth 0 h0) (3*d.C) (d.jet_test_bound 0 h0) R hRt
  simp only [d.jet_deriv 0 h0,d.jet_deriv₂ 0 h0] at hinit
  have hsum : (∫ s in 0..R,∫ x,d.rate 0 (s,x)+a (s,x)/2*(d.jet 2 (s,x)-d.jet 1 (s,x)) ∂(q s:Measure ℝ))=
      (∫ s in 0..R,N s)+(∫ s in 0..R,J s) := by
    rw [← intervalIntegral.integral_add hiN hiJ]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s∈Icc 0 R := by simpa only [uIcc_of_le hR] using hs
    apply integral_add
    · exact (integrable_const d.C).mono'
        ((d.rate_measurable 0).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ (fun x=>(d.bound 0 s hs' x).2))
    · exact (integrable_const (A*d.C)).mono'
        (((ha.comp (measurable_const.prodMk measurable_id)).div_const 2).mul
          (((d.jet_measurable 2).comp (measurable_const.prodMk measurable_id)).sub
            ((d.jet_measurable 1).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (ae_of_all _ (d.jet_generator_norm_bound a A hA hab s s hs' hs'))
  rw [hsum]
  change _=_+∫ s in 0..R,I s at hinit
  rw [scalar_probability_time_integral_swap (q R) (d.rate 0) (d.rate_measurable 0)
    R d.C hR (fun r hr x=>(d.bound 0 r hr x).2)] at hrates
  simp only [Prod.fst,Prod.snd] at hrates
  change _=(∫ s in 0..R,N s)+_ at hrates
  linarith

end ScalarACSpatialTest
end
end LSV
