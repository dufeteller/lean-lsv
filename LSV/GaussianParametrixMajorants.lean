import LSV.GaussianSpaceTimeConvolution

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Actual recursive space-time convolutions of the half-order Gaussian
majorant. This is a computed majorant family, not an assumed parametrix. -/
def gaussianSpaceTimeIterate (c A : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun t x=>A*gaussianSpaceTimeKernel c (1/2) t x
  | n+1 => fun t x=>∫ u in 0..t,∫ z,
      gaussianSpaceTimeIterate c A n u (x-z)*(A*gaussianSpaceTimeKernel c (1/2) (t-u) z)

theorem gaussianSpaceTimeIterate_formula
    (c A t x : ℝ) (hc : 0<c) (ht : 0<t) (n : ℕ) :
    gaussianSpaceTimeIterate c A n t x=
      A^(n+1)*gaussianSpaceTimeKernel c (((n:ℝ)+1)/2) t x := by
  induction n generalizing t x with
  | zero => simp only [gaussianSpaceTimeIterate,Nat.cast_zero,zero_add,pow_one]
  | succ n ih =>
    have hα : 0<((n:ℝ)+1)/2 := by positivity
    have hconv := (gaussianSpaceTimeKernel_convolution c (((n:ℝ)+1)/2) (1/2) t x hc hα (by norm_num) ht).2
    change (∫ u in 0..t,∫ z,gaussianSpaceTimeIterate c A n u (x-z)*
      (A*gaussianSpaceTimeKernel c (1/2) (t-u) z))=_
    have he : (∫ u in 0..t,∫ z,gaussianSpaceTimeIterate c A n u (x-z)*
        (A*gaussianSpaceTimeKernel c (1/2) (t-u) z))=
        ∫ u in 0..t,A^(n+2)*(∫ z,gaussianSpaceTimeKernel c (((n:ℝ)+1)/2) u (x-z)*
          gaussianSpaceTimeKernel c (1/2) (t-u) z) := by
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      rw [uIoo_of_le ht.le] at hu
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun z=>by dsimp only;rw [ih u (x-z) hu.1];ring)
    rw [he,intervalIntegral.integral_const_mul,hconv]
    congr 2
    push_cast
    ring

/-- The exact recursive space-time majorants have absolutely convergent
series at every positive time and every pair of spatial endpoints. -/
theorem gaussianSpaceTimeIterate_summable
    (c A t x : ℝ) (hc : 0<c) (ht : 0<t) :
    Summable (fun n=>gaussianSpaceTimeIterate c A n t x) := by
  simp_rw [gaussianSpaceTimeIterate_formula c A t x hc ht,gaussianSpaceTimeKernel,← mul_assoc]
  exact (gaussianTime_half_series_summable A t ht).mul_right _

/-- A two-factor Gaussian bound yields both integrability and the next
Gamma-normalized convolution bound. Thus no integrability of the proposed
parametrix product needs to be supplied as an extra premise. -/
theorem gaussianSpaceTimeKernel_convolution_bound
    (f g : ℝ × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (c α β t x A B : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (ht : 0<t)
    (hA : 0≤A) (_hB : 0≤B)
    (hfb : ∀ u∈Ioo 0 t,∀ z,|f (u,z)|≤A*gaussianSpaceTimeKernel c α u (x-z))
    (hgb : ∀ u∈Ioo 0 t,∀ z,|g (u,z)|≤B*gaussianSpaceTimeKernel c β (t-u) z) :
    Integrable (fun z=>f z*g z) ((volume.restrict (Ioc 0 t)).prod volume) ∧
    |∫ u in 0..t,∫ z,f (u,z)*g (u,z)|≤A*B*gaussianSpaceTimeKernel c (α+β) t x := by
  let F := fun z : ℝ × ℝ=>gaussianSpaceTimeKernel c α z.1 (x-z.2)*gaussianSpaceTimeKernel c β (t-z.1) z.2
  have hconv := gaussianSpaceTimeKernel_convolution c α β t x hc hα hβ ht
  have hbound : ∀ᵐ z ∂((volume.restrict (Ioc 0 t)).prod volume),‖f z*g z‖≤A*B*F z := by
    have htime : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc 0 t)).prod volume),z.1∈Ioo 0 t := by
      apply Measure.quasiMeasurePreserving_fst.ae
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [htime] with z hz
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hh := mul_le_mul (hfb z.1 hz z.2) (hgb z.1 hz z.2) (abs_nonneg _)
      (mul_nonneg hA (gaussianSpaceTimeKernel_pos c α z.1 (x-z.2) hc hα hz.1).le)
    convert hh using 1 <;> dsimp only [F] <;> ring
  have hi : Integrable (fun z=>f z*g z) ((volume.restrict (Ioc 0 t)).prod volume) :=
    (hconv.1.const_mul (A*B)).mono' (hf.mul hg).aestronglyMeasurable hbound
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_of_le ht.le,← integral_prod _ hi]
  have hn := norm_integral_le_integral_norm (μ:=((volume.restrict (Ioc 0 t)).prod volume)) (fun z=>f z*g z)
  have hh := integral_mono_ae hi.norm (hconv.1.const_mul (A*B)) hbound
  have he : (∫ z,A*B*F z ∂((volume.restrict (Ioc 0 t)).prod volume))=
      A*B*gaussianSpaceTimeKernel c (α+β) t x := by
    rw [integral_const_mul,integral_prod _ hconv.1]
    rw [← intervalIntegral.integral_of_le ht.le]
    rw [hconv.2]
  rw [he] at hh
  exact hn.trans hh

end
end LSV
