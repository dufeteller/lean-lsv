import LSV.ScalarFrozenGaussianPolynomial

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The absolute centered first moment is controlled by the actual Gaussian variance. -/
theorem scalarGaussian_centered_abs_moment (m : ℝ) (v : ℝ≥0) :
    (∫ y,|y-m| ∂gaussianReal m v)≤Real.sqrt (v:ℝ) := by
  have hL : MemLp (fun y : ℝ=>y-m) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).sub (memLp_const m)
  have hsq : (∫ y,(y-m)^2 ∂gaussianReal m v)=(v:ℝ) := by
    have h := variance_fun_id_gaussianReal (μ:=m) (v:=v)
    rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at h
    exact h
  have hLabs : MemLp (fun y : ℝ=>|y-m|) 2 (gaussianReal m v) := hL.abs
  have hvar := variance_nonneg (fun y : ℝ=>|y-m|) (gaussianReal m v)
  rw [variance_eq_sub hLabs] at hvar
  simp only [Pi.pow_apply,sq_abs] at hvar
  rw [hsq] at hvar
  apply (sq_le_sq₀ (integral_nonneg (fun y=>abs_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt v.coe_nonneg]
  linarith

theorem scalarGaussian_lipschitz_integrable (f : ℝ→ℝ) (K : ℝ≥0)
    (hL : LipschitzWith K f) (m : ℝ) (v : ℝ≥0) : Integrable f (gaussianReal m v) := by
  have hid : Integrable (fun y : ℝ=>y) (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  apply ((integrable_const |f 0|).add (hid.abs.const_mul (K:ℝ))).mono'
    hL.continuous.aestronglyMeasurable
  exact ae_of_all _ (fun y=>by
    have h := hL.norm_sub_le y 0
    have ht := abs_add_le (f y-f 0) (f 0)
    simp only [sub_zero,Real.norm_eq_abs] at h
    rw [sub_add_cancel] at ht
    change |f y|≤|f 0|+(K:ℝ)*|y|
    linarith)

/-- Gaussian averaging approximates evaluation for every Lipschitz test; boundedness
of the test is not needed because its Gaussian integrability is proved above. -/
theorem scalarGaussian_lipschitz_test_error (f : ℝ→ℝ) (K : ℝ≥0)
    (hL : LipschitzWith K f) (m x : ℝ) (v : ℝ≥0) :
    |(∫ y,f y ∂gaussianReal m v)-f x|≤(K:ℝ)*(Real.sqrt (v:ℝ)+|m-x|) := by
  have hf := scalarGaussian_lipschitz_integrable f K hL m v
  have hid : Integrable (fun y : ℝ=>y) (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hx : Integrable (fun y : ℝ=>y-x) (gaussianReal m v) := hid.sub (integrable_const x)
  have hm : Integrable (fun y : ℝ=>y-m) (gaussianReal m v) := hid.sub (integrable_const m)
  have hdist : (∫ y,|y-x| ∂gaussianReal m v)≤Real.sqrt (v:ℝ)+|m-x| := by
    calc
      _ ≤ ∫ y,(|y-m|+|m-x|) ∂gaussianReal m v :=
        integral_mono hx.abs (hm.abs.add (integrable_const _)) (fun y=>abs_sub_le y m x)
      _ = (∫ y,|y-m| ∂gaussianReal m v)+|m-x| := by
        rw [integral_add hm.abs (integrable_const _)];simp
      _ ≤ _ := add_le_add (scalarGaussian_centered_abs_moment m v) le_rfl
  have he : (∫ y,f y ∂gaussianReal m v)-f x=∫ y,(f y-f x) ∂gaussianReal m v := by
    rw [integral_sub hf (integrable_const _)];simp
  rw [he]
  calc
    _ ≤ ∫ y,|f y-f x| ∂gaussianReal m v := abs_integral_le_integral_abs
    _ ≤ ∫ y,(K:ℝ)*|y-x| ∂gaussianReal m v :=
      integral_mono (hf.sub (integrable_const _)).abs (hx.abs.const_mul _) (fun y=>by
        simpa only [Real.norm_eq_abs] using hL.norm_sub_le y x)
    _ = (K:ℝ)*(∫ y,|y-x| ∂gaussianReal m v) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist K.coe_nonneg

/-- Approximation of the identity for the normalized initial-point-frozen Gaussian.
The terminal-point-frozen kernel requires the separate variance-comparison estimate. -/
theorem scalarFrozenGaussian_lipschitz_test_error
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi : ℝ)
    (hst : s<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc s t,lo≤a (u,x) ∧ a (u,x)≤hi)
    (f : ℝ→ℝ) (K : ℝ≥0) (hL : LipschitzWith K f) :
    |(∫ y,f y*scalarFrozenGaussian a s t x y)-f x|≤
      (K:ℝ)*(Real.sqrt (hi*(t-s))+hi*(t-s)/2) := by
  let A := scalarFrozenVariance a s t x
  have hA : 0<A := scalarFrozenVariance_pos a ha s t x lo hi hst hlo hb
  have hAb := (scalarFrozenVariance_bounds a ha s t x lo hi hst.le hb).2
  have h := scalarGaussian_lipschitz_test_error f K hL (x-A/2) x (Real.toNNReal A)
  rw [integral_gaussianReal_eq_integral_smul (ne_of_gt (Real.toNNReal_pos.mpr hA)),
    Real.coe_toNNReal _ hA.le] at h
  have he : |x-A/2-x|=A/2 := by
    rw [show x-A/2-x=-(A/2) by ring,abs_neg,abs_of_nonneg (by positivity)]
  rw [he] at h
  simp only [smul_eq_mul] at h
  have ht : Real.sqrt A+A/2≤Real.sqrt (hi*(t-s))+hi*(t-s)/2 :=
    add_le_add (Real.sqrt_le_sqrt hAb) (div_le_div_of_nonneg_right hAb (by norm_num))
  simpa only [scalarFrozenGaussian,A,mul_comm] using h.trans (mul_le_mul_of_nonneg_left ht K.coe_nonneg)

end
end LSV
