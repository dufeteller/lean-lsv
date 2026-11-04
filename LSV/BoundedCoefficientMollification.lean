import LSV.CoefficientTimeExtension

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem bounded_factor_growth (f : ℝ × ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) : FactorSubGaussianGrowth f := by
  intro e he
  exact ⟨B,hB,fun t y => (hf (t,y)).trans (le_mul_of_one_le_right hB
    (Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg y))))⟩

theorem lsvMollify_congr_ae (n : ℕ) (f g : ℝ × ℝ → ℝ) (hfg : f =ᵐ[volume] g) :
    lsvMollify n f = lsvMollify n g :=
  convolution_congr (lsmul ℝ ℝ) (EventuallyEq.refl _ _) hfg

theorem lsvMollify_bounded (n : ℕ) (f : ℝ × ℝ → ℝ) (hm : Measurable f)
    (B : ℝ) (hf : ∀ z, |f z| ≤ B) (z : ℝ × ℝ) : |lsvMollify n f z| ≤ B := by
  rw [lsvMollify_eq_kernel_average n f z.1 z.2]
  have hi : Integrable (fun u : ℝ × ℝ => f (z.1-u.1,z.2-u.2)) (coefficientKernelMeasure n) := by
    apply (integrable_const B).mono' (hm.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ (fun u => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hf _)
  calc
    _ ≤ ∫ u, |f (z.1-u.1,z.2-u.2)| ∂coefficientKernelMeasure n := abs_integral_le_integral_abs
    _ ≤ ∫ _u, B ∂coefficientKernelMeasure n := integral_mono hi.abs (integrable_const B) (fun _ => hf _)
    _ = B := by simp

/-- Uniform bounds on weak derivatives need only hold almost everywhere.
The clipped representative is used only internally; convolution is unchanged. -/
theorem lsvMollify_ae_bounded (n : ℕ) (f : ℝ × ℝ → ℝ) (hm : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ᵐ z ∂volume, |f z| ≤ B) (z : ℝ × ℝ) :
    |lsvMollify n f z| ≤ B := by
  let g := fun z => max (-B) (min B (f z))
  have hg : Measurable g := measurable_const.max (measurable_const.min hm)
  have hgb : ∀ z, |g z| ≤ B := by
    intro z
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have heq : f =ᵐ[volume] g := by
    filter_upwards [hf] with z hz
    dsimp [g]
    rw [min_eq_right (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1]
  rw [lsvMollify_congr_ae n f g heq]
  exact lsvMollify_bounded n g hg B hgb z

theorem lsvMollify_interval_bounds (n : ℕ) (f : ℝ × ℝ → ℝ) (hm : Measurable f)
    (l u : ℝ) (hf : ∀ z, l ≤ f z ∧ f z ≤ u) (z : ℝ × ℝ) :
    l ≤ lsvMollify n f z ∧ lsvMollify n f z ≤ u := by
  have hb : ∀ z, |f z| ≤ |l|+|u| := fun z => abs_le.mpr
    ⟨by linarith [(hf z).1,neg_le_abs l,abs_nonneg u],
      by linarith [(hf z).2,le_abs_self u,abs_nonneg l]⟩
  have hi : Integrable (fun v : ℝ × ℝ => f (z.1-v.1,z.2-v.2)) (coefficientKernelMeasure n) := by
    apply (integrable_const (|l|+|u|)).mono' (hm.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ (fun v => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hb _)
  rw [lsvMollify_eq_kernel_average]
  constructor
  · simpa using integral_mono (integrable_const l) hi (fun v => (hf _).1)
  · simpa using integral_mono hi (integrable_const u) (fun v => (hf _).2)

theorem constant_time_extension_growth (T c : ℝ) (f : ℝ × ℝ → ℝ)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ y, |f (t,y)| ≤ C*Real.exp (e*y^2)) :
    FactorSubGaussianGrowth (extendedFactorDiffusion T c f) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := hg e he
  refine ⟨C+|c|,by positivity,?_⟩
  intro t y
  have hexp : 1 ≤ Real.exp (e*y^2) := Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg y))
  by_cases ht : t ∈ Icc 0 T
  · simp only [extendedFactorDiffusion,ite_eq_left ht]
    exact (hbound t ht y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg c)) (Real.exp_pos _).le)
  · simp only [extendedFactorDiffusion,ite_eq_right ht]
    exact (le_add_of_nonneg_left hC).trans (le_mul_of_one_le_right (by positivity) hexp)

/-- A generic version of the time extension, also applicable to a signed
first derivative when constructing the second spatial derivative of a. -/
theorem constant_time_extension_weak_derivative (T c : ℝ) (f D : ℝ × ℝ → ℝ)
    (hf : LocallyIntegrable (extendedFactorDiffusion T c f) volume)
    (hD : LocallyIntegrable (extendedFactorDrift T D) volume)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun y => f (t,y)) (fun y => D (t,y))) :
    HasWeakDirectionalDerivative (extendedFactorDiffusion T c f)
      (extendedFactorDrift T D) (0,1) := by
  apply sectionwise_factor_weak_derivative _ _ hf hD
  have hs := (ae_restrict_iff' measurableSet_Icc).mp hsec
  filter_upwards [hs] with t ht
  by_cases htime : t ∈ Icc 0 T
  · simpa only [extendedFactorDiffusion,extendedFactorDrift,ite_eq_left htime] using ht htime
  · simpa only [extendedFactorDiffusion,extendedFactorDrift,ite_eq_right htime] using
      constant_hasWeakScalarDerivative c

/-- The scaling law retains the decay in n for the second cutoff derivative. -/
theorem coefficientFactorCutoff_second_derivative (n : ℕ) (y : ℝ) :
    deriv (deriv (coefficientFactorCutoff n)) y =
      deriv (deriv (coefficientFactorCutoff 0)) (y/((n:ℝ)+1))/((n:ℝ)+1)^2 := by
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff 0) := (coefficientFactorCutoff 0).contDiff
  have hds : ContDiff ℝ ∞ (deriv (coefficientFactorCutoff 0)) := hs.deriv'
  have he : deriv (coefficientFactorCutoff n)=
      (fun y => deriv (coefficientFactorCutoff 0) (y/((n:ℝ)+1))/((n:ℝ)+1)) :=
    funext (coefficientFactorCutoff_derivative n)
  rw [he]
  have hd := (((hds.differentiable (by simp) _).hasDerivAt).comp y
    ((hasDerivAt_id y).div_const ((n:ℝ)+1))).div_const ((n:ℝ)+1)
  convert hd.deriv using 1 <;> simp only [Function.comp_def,id_eq] <;> field_simp <;> ring

theorem coefficientFactorCutoff_uniform_second_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, |deriv (deriv (coefficientFactorCutoff n)) y| ≤ C := by
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff 0) := (coefficientFactorCutoff 0).contDiff
  have hds : ContDiff ℝ ∞ (deriv (coefficientFactorCutoff 0)) := hs.deriv'
  have hdds : ContDiff ℝ ∞ (deriv (deriv (coefficientFactorCutoff 0))) := hds.deriv'
  obtain ⟨B,hB⟩ := (coefficientFactorCutoff 0).hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    hdds.continuous
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro n y
  rw [coefficientFactorCutoff_second_derivative,abs_div,
    abs_of_nonneg (sq_nonneg ((n:ℝ)+1))]
  apply (div_le_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mpr
  have hh : |deriv (deriv (coefficientFactorCutoff 0)) (y/((n:ℝ)+1))| ≤ max B 0 :=
    (hB _).trans (le_max_left _ _)
  exact hh.trans (le_mul_of_one_le_right (le_max_right _ _) (by
    have := Nat.cast_nonneg (α:=ℝ) n
    nlinarith))

end
end LSV
