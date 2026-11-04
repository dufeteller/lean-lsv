import LSV.ScalarRectangleEmbedding

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Point evaluation in one space dimension from the two square norms. -/
theorem scalar_interval_square_value_bound (A : ℝ) (hA : 0<A) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x∈Ioo 0 A, HasDerivAt f (g x) x)
    (x : ℝ) (hx : x∈Icc 0 A) :
    (f x)^2≤(∫ y in Icc 0 A, (f y)^2)/A+
      (∫ y in Icc 0 A, (f y)^2)+(∫ y in Icc 0 A, (g y)^2) := by
  have h := scalar_interval_value_bound A hA (fun y => (f y)^2) (fun y => 2*f y*g y)
    (hf.pow 2) ((continuous_const.mul hf).mul hg)
    (fun y hy => by convert (hd y hy).pow 2 using 1 <;> simp)
    x hx
  simp only [abs_pow,sq_abs] at h
  have hfi : Integrable (fun y => (f y)^2) (volume.restrict (Icc 0 A)) :=
    (hf.pow 2).integrableOn_Icc
  have hgi : Integrable (fun y => (g y)^2) (volume.restrict (Icc 0 A)) :=
    (hg.pow 2).integrableOn_Icc
  have hb := integral_mono (μ := volume.restrict (Icc 0 A))
    ((continuous_const.mul hf).mul hg).abs.integrableOn_Icc (hfi.add hgi)
    (fun y => by
      change |2*f y*g y|≤(f y)^2+(g y)^2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f y+g y),sq_nonneg (f y-g y)])
  simp only [Pi.add_apply,Pi.mul_apply] at hb
  rw [integral_add hfi hgi] at hb
  linarith

/-- An L2 bound for every vertical time slice from two space-time norms.
This is stronger than an almost-everywhere statement in the space variable. -/
theorem scalar_rectangle_slice_square_bound (T L : ℝ) (hL : 0<L)
    (F Fx : ℝ × ℝ → ℝ) (hF : Continuous F) (hFx : Continuous Fx)
    (hd : ∀ t, ∀ x∈Ioo 0 L, HasDerivAt (fun y => F (t,y)) (Fx (t,x)) x)
    (x : ℝ) (hx : x∈Icc 0 L) :
    (∫ t in Icc 0 T, (F (t,x))^2)≤
      (∫ t in Icc 0 T, ∫ y in Icc 0 L, (F (t,y))^2)/L+
      (∫ t in Icc 0 T, ∫ y in Icc 0 L, (F (t,y))^2)+
      (∫ t in Icc 0 T, ∫ y in Icc 0 L, (Fx (t,y))^2) := by
  have hI : Continuous (fun t => ∫ y in Icc 0 L, (F (t,y))^2) :=
    continuous_parametric_integral_of_continuous (hF.pow 2) isCompact_Icc
  have hJ : Continuous (fun t => ∫ y in Icc 0 L, (Fx (t,y))^2) :=
    continuous_parametric_integral_of_continuous (hFx.pow 2) isCompact_Icc
  have hi : Integrable (fun t => (F (t,x))^2) (volume.restrict (Icc 0 T)) :=
    ((hF.comp (continuous_id.prodMk continuous_const)).pow 2).integrableOn_Icc
  have hS : Integrable (fun t => (∫ y in Icc 0 L, (F (t,y))^2)/L+
      (∫ y in Icc 0 L, (F (t,y))^2)) (volume.restrict (Icc 0 T)) :=
    ((hI.div_const L).add hI).integrableOn_Icc
  have h := integral_mono (μ := volume.restrict (Icc 0 T)) hi
    (((hI.div_const L).add hI).add hJ).integrableOn_Icc
    (fun t => scalar_interval_square_value_bound L hL (fun y => F (t,y)) (fun y => Fx (t,y))
      (hF.comp (continuous_const.prodMk continuous_id))
      (hFx.comp (continuous_const.prodMk continuous_id)) (hd t) x hx)
  simp only [Pi.add_apply] at h
  rw [integral_add hS hJ.integrableOn_Icc,
    integral_add (hI.div_const L).integrableOn_Icc hI.integrableOn_Icc,integral_div] at h
  exact h

/-- The square of an increment is controlled by elapsed time times the
derivative energy. Continuity, rather than exterior derivatives, supplies
the initial and terminal values. -/
theorem scalar_interval_square_oscillation (A : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t∈Ioo 0 A, HasDerivAt f (g t) t)
    (x y : ℝ) (hx : x∈Icc 0 A) (hy : y∈Icc 0 A) :
    (f x-f y)^2≤|x-y| *(∫ t in Icc 0 A, (g t)^2) := by
  have hordered (u v : ℝ) (hu : u∈Icc 0 A) (hv : v∈Icc 0 A) (huv : u≤v) :
      (f v-f u)^2≤(v-u)*(∫ t in Icc 0 A, (g t)^2) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hf.continuousOn
      (fun t ht => hd t ⟨hu.1.trans_lt ht.1,ht.2.trans_le hv.2⟩) (hg.intervalIntegrable u v)
    rw [intervalIntegral.integral_of_le huv,← integral_Icc_eq_integral_Ioc] at he
    have hs : Integrable (fun t => (g t)^2) (volume.restrict (Icc u v)) :=
      (hg.pow 2).integrableOn_Icc
    have h := weighted_cauchy_schwarz (μ := volume.restrict (Icc u v))
      (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) g (ae_of_all _ (fun _ => zero_le_one))
      (by simpa using (integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ))
        (volume.restrict (Icc u v))))
      (by simpa only [one_mul,IntegrableOn] using
        (hg.integrableOn_Icc : IntegrableOn g (Icc u v) volume))
      (by simpa using hs)
    simp only [one_pow,mul_one,one_mul] at h
    have hc : (∫ _t in Icc u v, (1:ℝ))=v-u := by simp [huv]
    rw [hc,he] at h
    have hb := integral_mono_measure (μ := volume.restrict (Icc u v))
      (ν := volume.restrict (Icc 0 A)) (f := fun t => (g t)^2)
      (Measure.restrict_mono (Icc_subset_Icc hu.1 hv.2) le_rfl)
      (ae_of_all _ (fun t => sq_nonneg (g t))) (hg.pow 2).integrableOn_Icc
    exact h.trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr huv))
  by_cases h : x≤y
  · have hh := hordered x y hx hy h
    rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    nlinarith [hh]
  · have hh := hordered y x hy hx (le_of_not_ge h)
    simpa only [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] using hh

end
end LSV
