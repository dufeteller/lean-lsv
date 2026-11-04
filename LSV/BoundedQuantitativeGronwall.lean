import LSV.BoundedIntegralGronwall

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integral identity for the comparison exponential, including C=0. -/
theorem exponential_integral_equation (A C t : ℝ) (ht : 0≤t) :
    A*Real.exp (C*t)=A+C*(∫ s in Ioc 0 t,A*Real.exp (C*s)) := by
  have hd (s : ℝ) : HasDerivAt (fun s => A*Real.exp (C*s))
      (C*(A*Real.exp (C*s))) s := by
    convert (((hasDerivAt_id s).const_mul C).exp.const_mul A) using 1 <;> simp only [id_eq] <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=t) (fun s _ => hd s)
    ((by fun_prop : Continuous (fun s : ℝ => C*(A*Real.exp (C*s)))).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht,integral_const_mul] at he
  simp only [mul_zero,Real.exp_zero,mul_one] at he
  linarith

/-- Quantitative Gronwall for a merely measurable bounded nonnegative
error. No continuity of the error or differentiability of its expectation
is imposed. A constant forcing budget is retained explicitly. -/
theorem bounded_le_of_integral_gronwall
    (E : ℝ → ℝ) (T C B A : ℝ) (hC : 0≤C) (hB : 0≤B) (hA : 0≤A)
    (hEm : Measurable E) (hb : ∀ t∈Icc 0 T,0≤E t ∧ E t≤B)
    (he : ∀ t∈Icc 0 T,E t≤A+C*(∫ s in Ioc 0 t,E s)) :
    ∀ t∈Icc 0 T,E t≤A*Real.exp (C*t) := by
  let u := fun t : ℝ => A*Real.exp (C*t)
  let G := fun t : ℝ => max (E t-u t) 0
  have hu (t : ℝ) : 0≤u t := mul_nonneg hA (Real.exp_pos _).le
  have hum : Continuous u := by dsimp [u]; fun_prop
  have hGm : Measurable G := (hEm.sub hum.measurable).max measurable_const
  have hGb (t) (ht : t∈Icc 0 T) : 0≤G t ∧ G t≤B :=
    ⟨le_max_right _ _,max_le (by linarith [(hb t ht).2,hu t]) hB⟩
  have hEi (t) (ht : t∈Icc 0 T) : IntegrableOn E (Ioc 0 t) := by
    apply (integrable_const B).mono' hEm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := hb s ⟨hs.1.le,hs.2.trans ht.2⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hGi (t) (ht : t∈Icc 0 T) : IntegrableOn G (Ioc 0 t) := by
    apply (integrable_const B).mono' hGm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := hGb s ⟨hs.1.le,hs.2.trans ht.2⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hGe (t) (ht : t∈Icc 0 T) : G t≤C*(∫ s in Ioc 0 t,G s) := by
    have hui : IntegrableOn u (Ioc 0 t) := hum.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hdiff := integral_mono ((hEi t ht).sub hui) (hGi t ht)
      (fun s => le_max_left (E s-u s) 0)
    simp only [Pi.sub_apply] at hdiff
    rw [integral_sub (hEi t ht) hui] at hdiff
    have hexp := exponential_integral_equation A C t ht.1
    have hineq := mul_le_mul_of_nonneg_left hdiff hC
    apply max_le
    · dsimp [u] at hineq ⊢
      linarith [he t ht]
    · exact mul_nonneg hC (integral_nonneg (fun s => le_max_right _ _))
  have hz := bounded_zero_of_integral_gronwall G T C B hC hB hGm hGb hGe
  intro t ht
  have hh := le_max_left (E t-u t) 0
  rw [show max (E t-u t) 0=0 from hz t ht] at hh
  exact sub_nonpos.mp hh

end
end LSV
