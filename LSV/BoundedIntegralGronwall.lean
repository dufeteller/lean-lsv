import LSV.BoundedTimeLawEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- Zero-budget Gronwall for merely measurable bounded functions. This
avoids adding time continuity of a mean-square error to an SDE argument. -/
theorem bounded_zero_of_integral_gronwall
    (E : ℝ → ℝ) (T C B : ℝ) (hC : 0≤C) (hB : 0≤B)
    (hEm : Measurable E) (hb : ∀ t∈Icc 0 T,0≤E t ∧ E t≤B)
    (he : ∀ t∈Icc 0 T,E t≤C*(∫ s in Ioc 0 t,E s)) :
    ∀ t∈Icc 0 T,E t=0 := by
  have hi (t : ℝ) (ht : t∈Icc 0 T) : IntegrableOn E (Ioc 0 t) := by
    apply (integrable_const B).mono' hEm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hb' := hb s ⟨hs.1.le,hs.2.trans ht.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg hb'.1]
    exact hb'.2
  have hn (n : ℕ) : ∀ t∈Icc 0 T,E t≤B*(C*t)^n/(n.factorial:ℝ) := by
    induction n with
    | zero => simpa using fun t ht => (hb t ht).2
    | succ n ih =>
      intro t ht
      have hp : IntegrableOn (fun s : ℝ => B*(C*s)^n/(n.factorial:ℝ)) (Ioc 0 t) :=
        (by fun_prop : Continuous (fun s : ℝ => B*(C*s)^n/(n.factorial:ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hm := integral_mono_ae (hi t ht) hp (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact ih s ⟨hs.1.le,hs.2.trans ht.2⟩)
      apply (he t ht).trans ((mul_le_mul_of_nonneg_left hm hC).trans_eq ?_)
      have hf : (fun s : ℝ => B*(C*s)^n/(n.factorial:ℝ))=
          (fun s => (B*C^n/(n.factorial:ℝ))*s^n) := by funext s; rw [mul_pow]; ring
      rw [hf,integral_const_mul,← intervalIntegral.integral_of_le ht.1,integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      have hn0 : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn1 : (n:ℝ)+1≠0 := by positivity
      field_simp
      ring
  intro t ht
  have hl := ((Real.summable_pow_div_factorial (C*t)).tendsto_atTop_zero).const_mul B
  have hb' (n : ℕ) : E t≤B*((C*t)^n/(n.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using hn n t ht
  have hz : E t≤0 := by
    have h := ge_of_tendsto hl (Filter.Eventually.of_forall hb')
    simpa only [mul_zero] using h
  exact le_antisymm hz (hb t ht).1

end
end LSV
