import LSV.ScalarACTestPairing

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Bounded spatial jets with a Borel time derivative and actual primitive
identities. This interface does not ask for time differentiability everywhere. -/
structure ScalarACSpatialTest (R : ℝ) where
  jet : Fin 3 → ℝ × ℝ → ℝ
  rate : Fin 3 → ℝ × ℝ → ℝ
  jet_measurable : ∀ i,Measurable (jet i)
  rate_measurable : ∀ i,Measurable (rate i)
  C : ℝ
  C_nonneg : 0≤C
  bound : ∀ i t,t∈Icc 0 R → ∀ x,‖jet i (t,x)‖≤C ∧ ‖rate i (t,x)‖≤C
  jet_smooth : ∀ t∈Icc 0 R,ContDiff ℝ ∞ (fun x=>jet 0 (t,x))
  rate_smooth : ∀ t∈Icc 0 R,ContDiff ℝ ∞ (fun x=>rate 0 (t,x))
  jet_deriv : ∀ t∈Icc 0 R,deriv (fun x=>jet 0 (t,x))=(fun x=>jet 1 (t,x))
  jet_deriv₂ : ∀ t∈Icc 0 R,deriv (fun x=>jet 1 (t,x))=(fun x=>jet 2 (t,x))
  rate_deriv : ∀ t∈Icc 0 R,deriv (fun x=>rate 0 (t,x))=(fun x=>rate 1 (t,x))
  rate_deriv₂ : ∀ t∈Icc 0 R,deriv (fun x=>rate 1 (t,x))=(fun x=>rate 2 (t,x))
  primitive : ∀ i t,t∈Icc 0 R → ∀ x,
    jet i (t,x)=jet i (0,x)+∫ s in 0..t,rate i (s,x)

theorem scalar_intervalIntegrable_of_measurable_bound
    (f : ℝ → ℝ) (hf : Measurable f) (R C : ℝ) (hR : 0≤R)
    (hb : ∀ s∈Icc 0 R,‖f s‖≤C) : IntervalIntegrable f volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hb s ⟨hs.1.le,hs.2⟩

namespace ScalarACSpatialTest

theorem jet_test_bound {R : ℝ} (d : ScalarACSpatialTest R) (t) (ht : t∈Icc 0 R) (x) :
    |d.jet 0 (t,x)|+|deriv (fun x=>d.jet 0 (t,x)) x|+
      |deriv (deriv (fun x=>d.jet 0 (t,x))) x|≤3*d.C := by
  rw [d.jet_deriv t ht,d.jet_deriv₂ t ht]
  simpa only [Real.norm_eq_abs] using
    (show ‖d.jet 0 (t,x)‖+‖d.jet 1 (t,x)‖+‖d.jet 2 (t,x)‖≤3*d.C by
      linarith [(d.bound 0 t ht x).1,(d.bound 1 t ht x).1,(d.bound 2 t ht x).1])

theorem rate_test_bound {R : ℝ} (d : ScalarACSpatialTest R) (t) (ht : t∈Icc 0 R) (x) :
    |d.rate 0 (t,x)|+|deriv (fun x=>d.rate 0 (t,x)) x|+
      |deriv (deriv (fun x=>d.rate 0 (t,x))) x|≤3*d.C := by
  rw [d.rate_deriv t ht,d.rate_deriv₂ t ht]
  simpa only [Real.norm_eq_abs] using
    (show ‖d.rate 0 (t,x)‖+‖d.rate 1 (t,x)‖+‖d.rate 2 (t,x)‖≤3*d.C by
      linarith [(d.bound 0 t ht x).2,(d.bound 1 t ht x).2,(d.bound 2 t ht x).2])

def source {R : ℝ} (d : ScalarACSpatialTest R) (a : ℝ × ℝ → ℝ)
    (q : ℝ → ProbabilityMeasure ℝ) (r s : ℝ) : ℝ :=
  ∫ x,a (s,x)/2*(d.rate 2 (r,x)-d.rate 1 (r,x)) ∂(q s:Measure ℝ)

theorem source_measurable {R : ℝ} (d : ScalarACSpatialTest R)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) :
    Measurable (fun z : ℝ × ℝ=>d.source a q z.1 z.2) := by
  apply scalar_parameter_law_pairing_measurable q hq
    (fun z=>(a (z.1.2,z.2)/2)*(d.rate 2 (z.1.1,z.2)-d.rate 1 (z.1.1,z.2)))
  exact ((ha.comp (measurable_fst.snd.prodMk measurable_snd)).div_const 2).mul
    (((d.rate_measurable 2).comp (measurable_fst.fst.prodMk measurable_snd)).sub
      ((d.rate_measurable 1).comp (measurable_fst.fst.prodMk measurable_snd)))

theorem generator_norm_bound {R : ℝ} (d : ScalarACSpatialTest R)
    (a : ℝ × ℝ → ℝ) (A : ℝ) (hA : 0≤A)
    (ha : ∀ t∈Icc 0 R,∀ x,|a (t,x)|≤A) (r s) (hr : r∈Icc 0 R) (hs : s∈Icc 0 R) (x) :
    ‖a (s,x)/2*(d.rate 2 (r,x)-d.rate 1 (r,x))‖≤A*d.C := by
  calc
    _ ≤ (A/2)*(2*d.C) := by
      rw [norm_mul,norm_div,Real.norm_eq_abs,show ‖(2:ℝ)‖=2 by norm_num]
      exact mul_le_mul (div_le_div_of_nonneg_right (ha s hs x) (by norm_num))
        ((norm_sub_le _ _).trans (by linarith [(d.bound 2 r hr x).2,(d.bound 1 r hr x).2]))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem source_bound {R : ℝ} (d : ScalarACSpatialTest R)
    (a : ℝ × ℝ → ℝ) (q : ℝ → ProbabilityMeasure ℝ) (A : ℝ) (hA : 0≤A)
    (ha : ∀ t∈Icc 0 R,∀ x,|a (t,x)|≤A) (r s) (hr : r∈Icc 0 R) (hs : s∈Icc 0 R) :
    ‖d.source a q r s‖≤A*d.C := by
  simpa only [source,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=(q s:Measure ℝ))
      (ae_of_all _ (d.generator_norm_bound a A hA ha r s hr hs))

/-- The weak equation for each fixed spatial rate gives its exact increment
from r to R. Thus the key input of the AC pairing lemma is derived from the
original compact-test equation, not presumed. -/
theorem rate_pairing_increment {R : ℝ} (d : ScalarACSpatialTest R) (hR : 0≤R)
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (A : ℝ) (hA : 0≤A)
    (hab : ∀ t∈Icc 0 R,∀ x,|a (t,x)|≤A)
    (heq : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t∈Icc 0 R,
      (∫ x,f x ∂(q t:Measure ℝ))=(∫ x,f x ∂(q 0:Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s:Measure ℝ))
    (r) (hr : r∈Icc 0 R) :
    (∫ x,d.rate 0 (r,x) ∂(q R:Measure ℝ))=(∫ x,d.rate 0 (r,x) ∂(q r:Measure ℝ))+
      ∫ s in r..R,d.source a q r s := by
  have he := scalar_continuous_equation_bounded_test q hq a ha R A hA hab heq
    (fun x=>d.rate 0 (r,x)) (d.rate_smooth r hr) (3*d.C) (d.rate_test_bound r hr)
  simp only [d.rate_deriv r hr,d.rate_deriv₂ r hr] at he
  have hi := scalar_intervalIntegrable_of_measurable_bound (d.source a q r)
    ((d.source_measurable a ha q hq).comp (measurable_const.prodMk measurable_id)) R (A*d.C) hR
    (fun s hs=>d.source_bound a q A hA hab r s hr hs)
  have his := (IntervalIntegrable.trans_iff (by simpa only [uIcc_of_le hR] using hr)).mp hi
  have hsplit := intervalIntegral.integral_add_adjacent_intervals his.1 his.2
  have h1 := he R ⟨hR,le_rfl⟩
  have h2 := he r hr
  change _=_+∫ s in 0..R,d.source a q r s at h1
  change _=_+∫ s in 0..r,d.source a q r s at h2
  linarith

end ScalarACSpatialTest
end
end LSV
