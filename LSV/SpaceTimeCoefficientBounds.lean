import LSV.SpaceTimeCoefficientMollifier

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def CoefficientSubGaussianGrowth (f : CoefficientSpace → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C*Real.exp (e*z.2.2^2)

def CoefficientSubquadraticGrowth (f : CoefficientSpace → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C+e*z.2.2^2

theorem coefficientGrowth_locallyIntegrable (f : CoefficientSpace → ℝ)
    (hm : Measurable f) (hg : CoefficientSubGaussianGrowth f) : LocallyIntegrable f volume := by
  obtain ⟨C,hC,hb⟩ := hg 1 (by norm_num)
  have hc : Continuous (fun z : CoefficientSpace => C*Real.exp (z.2.2^2)) := by fun_prop
  apply hc.locallyIntegrable.mono hm.aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)] using hb z)

theorem coefficient_subquadratic_implies_growth (f : CoefficientSpace → ℝ)
    (hg : CoefficientSubquadraticGrowth f) : CoefficientSubGaussianGrowth f := by
  intro e he
  obtain ⟨C,hC,hb⟩ := hg e he
  refine ⟨C+1,by positivity,?_⟩
  intro z
  have hx := Real.add_one_le_exp (e*z.2.2^2)
  have h1 : 1 ≤ Real.exp (e*z.2.2^2) := Real.one_le_exp_iff.mpr (by positivity)
  have hCexp := mul_le_mul_of_nonneg_left h1 hC
  nlinarith [hb z]

theorem coefficientSpaceMollify_bounded (n : ℕ) (f : CoefficientSpace → ℝ)
    (hm : Measurable f) (B : ℝ) (hb : ∀ z, |f z| ≤ B) (z : CoefficientSpace) :
    |coefficientSpaceMollify n f z| ≤ B := by
  have hi : Integrable (fun u => f (z-u)) (coefficientSpaceKernelMeasure n) := by
    apply (integrable_const B).mono' (hm.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ (fun u => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hb (z-u))
  rw [coefficientSpaceMollify_average]
  apply (abs_integral_le_integral_abs).trans
  have h := integral_mono_ae hi.abs (integrable_const B) (ae_of_all _ (fun u => hb (z-u)))
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem coefficientSpaceMollify_growth (f : CoefficientSpace → ℝ)
    (hm : Measurable f) (hg : CoefficientSubGaussianGrowth f) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |coefficientSpaceMollify n f z| ≤ C*Real.exp (e*z.2.2^2) := by
  intro e he
  obtain ⟨C,hC,hb⟩ := hg (e/2) (half_pos he)
  refine ⟨C*Real.exp e,by positivity,?_⟩
  intro n z
  have hbound : ∀ᵐ u ∂coefficientSpaceKernelMeasure n,
      |f (z-u)| ≤ (C*Real.exp e)*Real.exp (e*z.2.2^2) := by
    filter_upwards [coefficientSpaceKernelMeasure_support n] with u hu
    have hu2 : u.2.2^2 ≤ 1 := by nlinarith [sq_abs u.2.2,abs_nonneg u.2.2]
    have hsq : (z.2.2-u.2.2)^2 ≤ 2*z.2.2^2+2 := by
      nlinarith [sq_nonneg (z.2.2+u.2.2)]
    have heq : C*Real.exp ((e/2)*(z.2.2-u.2.2)^2) ≤
        (C*Real.exp e)*Real.exp (e*z.2.2^2) := by
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hsq (half_pos he).le]
    exact (hb (z-u)).trans heq
  have hi : Integrable (fun u => f (z-u)) (coefficientSpaceKernelMeasure n) :=
    (integrable_const _).mono' (hm.comp (by fun_prop)).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hbound)
  rw [coefficientSpaceMollify_average]
  apply abs_integral_le_integral_abs.trans
  have hh := integral_mono_ae hi.abs (integrable_const _) hbound
  simpa only [integral_const,probReal_univ,one_smul] using hh

/-- Subquadratic growth of the logarithm, with constants independent of
the smoothing index, time and price. -/
theorem coefficientSpaceMollify_subquadratic (f : CoefficientSpace → ℝ)
    (hm : Measurable f) (hg : CoefficientSubquadraticGrowth f) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |coefficientSpaceMollify n f z| ≤ C+e*z.2.2^2 := by
  intro e he
  obtain ⟨C,hC,hb⟩ := hg (e/2) (half_pos he)
  refine ⟨C+e,by positivity,?_⟩
  intro n z
  have hbound : ∀ᵐ u ∂coefficientSpaceKernelMeasure n, |f (z-u)| ≤ C+e+e*z.2.2^2 := by
    filter_upwards [coefficientSpaceKernelMeasure_support n] with u hu
    have hu2 : u.2.2^2 ≤ 1 := by nlinarith [sq_abs u.2.2,abs_nonneg u.2.2]
    have hsq : (z.2.2-u.2.2)^2 ≤ 2*z.2.2^2+2 := by nlinarith [sq_nonneg (z.2.2+u.2.2)]
    have hh := hb (z-u)
    change |f (z-u)| ≤ C+(e/2)*(z.2.2-u.2.2)^2 at hh
    nlinarith [mul_le_mul_of_nonneg_left hsq (half_pos he).le]
  have hi : Integrable (fun u => f (z-u)) (coefficientSpaceKernelMeasure n) :=
    (integrable_const _).mono' (hm.comp (by fun_prop)).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hbound)
  rw [coefficientSpaceMollify_average]
  apply abs_integral_le_integral_abs.trans
  have hh := integral_mono_ae hi.abs (integrable_const _) hbound
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem coefficientSpaceMollify_ae_growth (D : CoefficientSpace → ℝ) (hm : Measurable D)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume, |D z| ≤ C*Real.exp (e*z.2.2^2)) :
    (LocallyIntegrable D volume) ∧
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |coefficientSpaceMollify n D z| ≤ C*Real.exp (e*z.2.2^2)) := by
  obtain ⟨D₀,hm₀,heq,hg₀⟩ := ae_subgaussian_growth_representative volume D
    (fun z => z.2.2) hm (by fun_prop) hg
  refine ⟨(coefficientGrowth_locallyIntegrable D₀ hm₀ hg₀).congr heq,?_⟩
  have hb := coefficientSpaceMollify_growth D₀ hm₀ hg₀
  intro e he
  obtain ⟨C,hC,hb⟩ := hb e he
  refine ⟨C,hC,?_⟩
  intro n z
  rw [← coefficientSpaceMollify_congr_ae n D₀ D heq]
  exact hb n z

/-- Common bounds and convergence for one weak direction. No other
directional derivative is assumed or inferred. -/
theorem coefficientSpaceMollify_weak_derivative_properties (f D : CoefficientSpace → ℝ)
    (v : CoefficientSpace) (hw : HasWeakCoefficientDerivative f D v) (hm : Measurable D)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume, |D z| ≤ C*Real.exp (e*z.2.2^2)) :
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |fderiv ℝ (coefficientSpaceMollify n f) z v| ≤ C*Real.exp (e*z.2.2^2)) ∧
    (∀ᵐ z ∂volume, Tendsto (fun n => fderiv ℝ (coefficientSpaceMollify n f) z v)
      atTop (𝓝 (D z))) := by
  have hh := (coefficientSpaceMollify_ae_growth D hm hg).2
  simp_rw [coefficientSpaceMollify_weak_derivative f D v hw]
  exact ⟨hh,coefficientSpaceMollify_ae_tendsto D hw.2.1⟩

end
end LSV
