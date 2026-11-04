import LSV.ScalarAllMixedOrders

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Oscillation on a closed interval, requiring derivatives only in its
interior. Continuity supplies both endpoint values. -/
theorem scalar_interval_oscillation (A : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t∈Ioo 0 A, HasDerivAt f (g t) t)
    (x y : ℝ) (hx : x∈Icc 0 A) (hy : y∈Icc 0 A) :
    |f x-f y|≤∫ t in Icc 0 A, |g t| := by
  have hordered (u v : ℝ) (hu : u∈Icc 0 A) (hv : v∈Icc 0 A) (huv : u≤v) :
      |f v-f u|≤∫ t in Icc 0 A, |g t| := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hf.continuousOn
      (fun t ht => hd t ⟨hu.1.trans_lt ht.1,ht.2.trans_le hv.2⟩) (hg.intervalIntegrable u v)
    have hb := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) huv
    rw [he] at hb
    simp only [Real.norm_eq_abs] at hb
    rw [intervalIntegral.integral_of_le huv,← integral_Icc_eq_integral_Ioc] at hb
    exact hb.trans (integral_mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hu.1 hv.2) le_rfl)
      (ae_of_all _ (fun t => abs_nonneg (g t))) hg.abs.integrableOn_Icc)
  by_cases h : x≤y
  · rw [abs_sub_comm]; exact hordered x y hx hy h
  · exact hordered y x hy hx (le_of_not_ge h)

/-- Elementary one-dimensional Sobolev estimate on the closed interval.
It controls an actual point value, including endpoints, by integral norms. -/
theorem scalar_interval_value_bound (A : ℝ) (hA : 0<A) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t∈Ioo 0 A, HasDerivAt f (g t) t)
    (x : ℝ) (hx : x∈Icc 0 A) :
    |f x|≤(∫ t in Icc 0 A, |f t|)/A+(∫ t in Icc 0 A, |g t|) := by
  let B := ∫ t in Icc 0 A, |g t|
  have hb (y : ℝ) (hy : y∈Icc 0 A) : |f x|≤|f y|+B := by
    have h := scalar_interval_oscillation A f g hf hg hd x y hx hy
    have htri : |f x|≤|f x-f y|+|f y| := by
      simpa only [sub_zero] using abs_sub_le (f x) (f y) 0
    linarith
  have hi := integral_mono_ae (μ := volume.restrict (Icc 0 A)) (integrable_const |f x|)
    (hf.abs.integrableOn_Icc.add (integrable_const B))
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => hb y hy))
  have hc (c : ℝ) : (∫ _t in Icc 0 A, c)=A*c := by
    simp [hA.le]
  simp only [Pi.add_apply] at hi
  rw [integral_add hf.abs.integrableOn_Icc (integrable_const B),hc,hc] at hi
  have hh : |f x|≤((∫ t in Icc 0 A, |f t|)+A*B)/A :=
    (le_div_iff₀ hA).2 (by nlinarith [hi])
  simpa only [add_div,mul_div_cancel_left₀ B (ne_of_gt hA)] using hh

/-- A deliberately coarse L1 estimate from a square budget, useful without
any normalization of Lebesgue measure on the period. -/
theorem scalar_abs_integral_le_square (A : ℝ) (hA : 0≤A) (f : ℝ → ℝ)
    (hf : Continuous f) :
    (∫ x in Icc 0 A, |f x|)≤A+(∫ x in Icc 0 A, (f x)^2) := by
  have hs : Integrable (fun x : ℝ => (f x)^2) (volume.restrict (Icc 0 A)) :=
    (hf.pow 2).integrableOn_Icc
  have hi := integral_mono (μ := volume.restrict (Icc 0 A)) hf.abs.integrableOn_Icc
    ((integrable_const 1).add hs)
    (fun x => by
      change |f x|≤1+(f x)^2
      nlinarith [sq_nonneg (|f x|-1),sq_abs (f x)])
  simp only [Pi.add_apply,Pi.pow_apply] at hi
  rw [integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun x => (f x)^2)
    (integrable_const 1) hs] at hi
  simpa [hA] using hi

end
end LSV
