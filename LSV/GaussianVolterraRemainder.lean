import LSV.GaussianSignedPicardSeries

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A temporal Gamma factor convolved with a Gaussian spatial envelope.
The first factor has no spatial decay assumption. -/
theorem gaussianTimeSpace_product_integrable
    (c α β t y : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (ht : 0<t) :
    Integrable (fun z : ℝ × ℝ=>gaussianTimeKernel α z.1*
      gaussianSpaceTimeKernel c β (t-z.1) (z.2-y))
      ((volume.restrict (Ioc 0 t)).prod volume) ∧
    (∫ u in 0..t,∫ z,gaussianTimeKernel α u*
      gaussianSpaceTimeKernel c β (t-u) (z-y))=gaussianTimeKernel (α+β) t := by
  let F := fun z : ℝ × ℝ=>gaussianTimeKernel α z.1*gaussianSpaceTimeKernel c β (t-z.1) (z.2-y)
  let g := fun u=>gaussianTimeKernel α u*gaussianTimeKernel β (t-u)
  have htc := gaussianTimeKernel_convolution α β t hα hβ ht
  have hslice (u : ℝ) (hu : u∈Ioo 0 t) : Integrable (fun z=>F (u,z)) ∧ (∫ z,F (u,z))=g u := by
    have hi := gaussianHeatKernel_integrable (c*(t-u)) (mul_pos hc (sub_pos.mpr hu.2))
    have his := ((measurePreserving_sub_right volume y).integrable_comp hi.aestronglyMeasurable).mpr hi
    refine ⟨?_,?_⟩
    · exact (his.const_mul (gaussianTimeKernel β (t-u))).const_mul (gaussianTimeKernel α u)
    · simp only [F,gaussianSpaceTimeKernel,integral_const_mul]
      rw [integral_sub_right_eq_self,gaussianHeatKernel_integral _ (mul_pos hc (sub_pos.mpr hu.2)),mul_one]
  have hpos (u z : ℝ) (hu : u∈Ioo 0 t) : 0≤F (u,z) :=
    mul_nonneg (gaussianTimeKernel_pos α u hα hu.1).le
      (gaussianSpaceTimeKernel_pos c β (t-u) (z-y) hc hβ (sub_pos.mpr hu.2)).le
  have hm : Measurable F := by unfold F gaussianSpaceTimeKernel gaussianTimeKernel gaussianHeatKernel; fun_prop
  have hi : Integrable F ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono (fun u hu=>(hslice u hu).1),?_⟩
    have hgi : IntegrableOn g (Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp htc.1).mono_set Ioo_subset_Ioc_self
    apply hgi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hpos u _ hu)]
    exact (hslice u hu).2.symm
  refine ⟨hi,?_⟩
  calc
    _ = ∫ u in 0..t,g u := by
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      rw [uIoo_of_le ht.le] at hu
      exact (hslice u hu).2
    _ = _ := htc.2

/-- The actual Volterra action at initial time zero. -/
def signedVolterraAction (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) : ℝ × ℝ → ℝ :=
  fun w=>∫ u in 0..w.1,∫ z,f (u,z)*H ((u,w.1),(z,w.2))

theorem signedVolterraAction_measurable (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel)
    (hf : Measurable f) (hH : Measurable H) : Measurable (signedVolterraAction f H) := by
  let K : SignedParabolicKernel := fun w=>f (w.1.2,w.2.2)
  have hm : Measurable K := hf.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  have he : Measurable (fun w : ℝ × ℝ=>(((0:ℝ),w.1),((0:ℝ),w.2))) := by fun_prop
  have hh := (signedParabolicConvolution_measurable K H hm hH).comp he
  exact hh

/-- A spatially uniform temporal bound is enough to integrate against the
defect. Thus the remainder need not possess a Gaussian bound in space. -/
theorem signedVolterraAction_bound
    (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hf : Measurable f) (hH : Measurable H)
    (T c α β D C : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (hD : 0≤D) (_hC : 0≤C)
    (hfb : ∀ u∈Ioc 0 T,∀ z,|f (u,z)|≤D*gaussianTimeKernel α u)
    (hHb : HasGaussianKernelBound H T c β C)
    (t y : ℝ) (ht : 0<t) (htT : t≤T) :
    Integrable (fun z : ℝ × ℝ=>f z*H ((z.1,t),(z.2,y)))
      ((volume.restrict (Ioc 0 t)).prod volume) ∧
    |signedVolterraAction f H (t,y)|≤D*C*gaussianTimeKernel (α+β) t := by
  let F := fun z : ℝ × ℝ=>gaussianTimeKernel α z.1*gaussianSpaceTimeKernel c β (t-z.1) (z.2-y)
  have hconv := gaussianTimeSpace_product_integrable c α β t y hc hα hβ ht
  have hbound : ∀ᵐ z ∂((volume.restrict (Ioc 0 t)).prod volume),
      ‖f z*H ((z.1,t),(z.2,y))‖≤D*C*F z := by
    have htime : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc 0 t)).prod volume),z.1∈Ioo 0 t := by
      apply Measure.quasiMeasurePreserving_fst.ae
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [htime] with z hz
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hh := mul_le_mul (hfb z.1 ⟨hz.1,hz.2.le.trans htT⟩ z.2)
      (hHb z.1 t hz.1.le hz.2 htT z.2 y) (abs_nonneg _)
      (mul_nonneg hD (gaussianTimeKernel_pos α z.1 hα hz.1).le)
    convert hh using 1 <;> dsimp only [F] <;> ring
  have hprod : Measurable (fun z : ℝ × ℝ=>f z*H ((z.1,t),(z.2,y))) :=
    hf.mul (hH.comp (by fun_prop))
  have hi := (hconv.1.const_mul (D*C)).mono' hprod.aestronglyMeasurable hbound
  refine ⟨hi,?_⟩
  rw [signedVolterraAction,intervalIntegral.integral_of_le ht.le,← integral_prod _ hi]
  have hn := norm_integral_le_integral_norm (μ:=((volume.restrict (Ioc 0 t)).prod volume))
    (fun z : ℝ × ℝ=>f z*H ((z.1,t),(z.2,y)))
  have hh := integral_mono_ae hi.norm (hconv.1.const_mul (D*C)) hbound
  have he : (∫ z,D*C*F z ∂((volume.restrict (Ioc 0 t)).prod volume))=D*C*gaussianTimeKernel (α+β) t := by
    rw [integral_const_mul,integral_prod _ hconv.1,← intervalIntegral.integral_of_le ht.le,hconv.2]
  rw [he] at hh
  exact hn.trans hh

def signedVolterraIterate (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) : ℕ → ℝ × ℝ → ℝ
  | 0 => f
  | n+1 => signedVolterraAction (signedVolterraIterate f H n) H

theorem signedVolterraIterate_measurable (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel)
    (hf : Measurable f) (hH : Measurable H) (n : ℕ) :
    Measurable (signedVolterraIterate f H n) := by
  induction n with
  | zero => exact hf
  | succ n hn => exact signedVolterraAction_measurable _ _ hn hH

theorem signedVolterraIterate_bound
    (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hf : Measurable f) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hfb : ∀ u∈Ioc 0 T,∀ z,|f (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C) (n : ℕ) :
    ∀ t∈Ioc 0 T,∀ y,|signedVolterraIterate f H n (t,y)|≤
      D*C^n*gaussianTimeKernel (((n : ℝ)+1)/2) t := by
  induction n with
  | zero => simpa [signedVolterraIterate] using hfb
  | succ n hn =>
    intro t ht y
    have hh := (signedVolterraAction_bound _ _ (signedVolterraIterate_measurable f H hf hH n)
      hH T c (((n : ℝ)+1)/2) (1/2) (D*C^n) C hc (by positivity) (by norm_num)
      (mul_nonneg hD (pow_nonneg hC _)) hC hn hHb t y ht.1 ht.2).2
    have he : ((n : ℝ)+1)/2+1/2=(((n+1 : ℕ) : ℝ)+1)/2 := by push_cast; ring
    simpa only [signedVolterraIterate,he,pow_succ,mul_assoc] using hh

theorem signedVolterraIterate_product_integrable
    (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hf : Measurable f) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hfb : ∀ u∈Ioc 0 T,∀ z,|f (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (n : ℕ) (t y : ℝ) (ht : 0<t) (htT : t≤T) :
    Integrable (fun z : ℝ × ℝ=>signedVolterraIterate f H n z*H ((z.1,t),(z.2,y)))
      ((volume.restrict (Ioc 0 t)).prod volume) :=
  (signedVolterraAction_bound _ _ (signedVolterraIterate_measurable f H hf hH n) hH
    T c (((n : ℝ)+1)/2) (1/2) (D*C^n) C hc (by positivity) (by norm_num)
    (mul_nonneg hD (pow_nonneg hC _)) hC
    (signedVolterraIterate_bound f H hf hH T c D C hc hD hC hfb hHb n) hHb t y ht htT).1

/-- The Gamma series starting with the unscaled initial remainder. -/
theorem gaussianTime_half_remainder_summable (c t : ℝ) (ht : 0<t) :
    Summable (fun n : ℕ=>c^n*gaussianTimeKernel (((n : ℝ)+1)/2) t) := by
  by_cases hc : c=0
  · subst c
    apply (summable_nat_add_iff 1).mp
    simpa only [pow_succ,mul_zero,zero_mul] using
      (summable_zero : Summable (fun _ : ℕ=>(0:ℝ)))
  have hh := (gaussianTime_half_series_summable c t ht).div_const c
  convert hh using 1
  funext n
  rw [pow_succ]
  field_simp

theorem signedVolterraIterate_summable
    (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hf : Measurable f) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hfb : ∀ u∈Ioc 0 T,∀ z,|f (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (t y : ℝ) (ht : 0<t) (htT : t≤T) :
    Summable (fun n=>signedVolterraIterate f H n (t,y)) := by
  apply ((gaussianTime_half_remainder_summable C t ht).mul_left D).of_norm_bounded
  intro n
  simpa only [Real.norm_eq_abs,mul_assoc] using
    signedVolterraIterate_bound f H hf hH T c D C hc hD hC hfb hHb n t ⟨ht,htT⟩ y

/-- Every iterated remainder tends to zero without any Gaussian spatial
bound or initial position moment. -/
theorem signedVolterraIterate_tendsto_zero
    (f : ℝ × ℝ → ℝ) (H : SignedParabolicKernel) (hf : Measurable f) (hH : Measurable H)
    (T c D C : ℝ) (hc : 0<c) (hD : 0≤D) (hC : 0≤C)
    (hfb : ∀ u∈Ioc 0 T,∀ z,|f (u,z)|≤D*gaussianTimeKernel (1/2) u)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (t y : ℝ) (ht : 0<t) (htT : t≤T) :
    Tendsto (fun n=>signedVolterraIterate f H n (t,y)) atTop (𝓝 0) :=
  (signedVolterraIterate_summable f H hf hH T c D C hc hD hC hfb hHb t y ht htT).tendsto_atTop_zero

end
end LSV
