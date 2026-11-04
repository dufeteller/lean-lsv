import LSV.GaussianSignedPicardGlobalBound

open MeasureTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A signed kernel with a Gaussian envelope has an integrable terminal
slice, with an L1 budget independent of its starting position. -/
theorem gaussianBoundedKernel_terminal_integrable
    (P : SignedParabolicKernel) (hP : Measurable P)
    (T c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hb : HasGaussianKernelBound P T c 1 B)
    (s t x : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Integrable (fun y=>P ((s,t),(x,y))) ∧
      (∫ y,|P ((s,t),(x,y))|)≤B := by
  have hv : 0<c*(t-s) := mul_pos hc (sub_pos.mpr hst)
  have hg := (gaussianHeatKernel_integrable _ hv).comp_sub_left x
  have hm : Measurable (fun y=>P ((s,t),(x,y))) := hP.comp (by fun_prop)
  have he (y : ℝ) : |P ((s,t),(x,y))|≤B*gaussianHeatKernel (c*(t-s)) (x-y) := by
    simpa only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] using hb s t hs hst ht x y
  have hi : Integrable (fun y=>P ((s,t),(x,y))) :=
    (hg.const_mul B).mono' hm.aestronglyMeasurable (ae_of_all _ (fun y=>by
      simpa only [Real.norm_eq_abs] using he y))
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi.abs (hg.const_mul B) (ae_of_all _ he)
  simpa only [integral_const_mul,integral_sub_left_eq_self,gaussianHeatKernel_integral _ hv,mul_one] using h

/-- The same envelope also controls the initial-position slice. This
is an analytic integrability statement, not an assertion of invariance. -/
theorem gaussianBoundedKernel_source_integrable
    (P : SignedParabolicKernel) (hP : Measurable P)
    (T c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hb : HasGaussianKernelBound P T c 1 B)
    (s t y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Integrable (fun x=>P ((s,t),(x,y))) ∧
      (∫ x,|P ((s,t),(x,y))|)≤B := by
  have hv : 0<c*(t-s) := mul_pos hc (sub_pos.mpr hst)
  have hg := (gaussianHeatKernel_integrable _ hv).comp_sub_right y
  have hm : Measurable (fun x=>P ((s,t),(x,y))) := hP.comp (by fun_prop)
  have he (x : ℝ) : |P ((s,t),(x,y))|≤B*gaussianHeatKernel (c*(t-s)) (x-y) := by
    simpa only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] using hb s t hs hst ht x y
  have hi : Integrable (fun x=>P ((s,t),(x,y))) :=
    (hg.const_mul B).mono' hm.aestronglyMeasurable (ae_of_all _ (fun x=>by
      simpa only [Real.norm_eq_abs] using he x))
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi.abs (hg.const_mul B) (ae_of_all _ he)
  simpa only [integral_const_mul,integral_sub_right_eq_self,gaussianHeatKernel_integral _ hv,mul_one] using h

/-- Integrability of the actual Chapman--Kolmogorov product follows
from the two Gaussian bounds and the proved Gaussian convolution formula. -/
theorem gaussianBoundedKernel_composition_integrable
    (P : SignedParabolicKernel) (hP : Measurable P)
    (T c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hb : HasGaussianKernelBound P T c 1 B)
    (s u t x y : ℝ) (hs : 0≤s) (hsu : s<u) (hut : u<t) (ht : t≤T) :
    Integrable (fun z=>P ((s,u),(x,z))*P ((u,t),(z,y))) ∧
      (∫ z,|P ((s,u),(x,z))*P ((u,t),(z,y))|)≤
        B^2*gaussianHeatKernel (c*(t-s)) (x-y) := by
  have hv₁ : 0<c*(u-s) := mul_pos hc (sub_pos.mpr hsu)
  have hv₂ : 0<c*(t-u) := mul_pos hc (sub_pos.mpr hut)
  have hg := gaussianHeatKernel_shifted_convolution (c*(u-s)) (c*(t-u)) x y hv₁ hv₂
  have hm : Measurable (fun z=>P ((s,u),(x,z))*P ((u,t),(z,y))) :=
    (hP.comp (by fun_prop)).mul (hP.comp (by fun_prop))
  have he (z : ℝ) : |P ((s,u),(x,z))*P ((u,t),(z,y))|≤
      B^2*(gaussianHeatKernel (c*(u-s)) (x-z)*gaussianHeatKernel (c*(t-u)) (z-y)) := by
    have h₁ := hb s u hs hsu (hut.le.trans ht) x z
    have h₂ := hb u t (hs.trans hsu.le) hut ht z y
    simp only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] at h₁ h₂
    rw [abs_mul]
    have h := mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hB (gaussianHeatKernel_pos _ _ hv₁).le)
    convert h using 1 <;> ring
  have hi : Integrable (fun z=>P ((s,u),(x,z))*P ((u,t),(z,y))) :=
    (hg.1.const_mul (B^2)).mono' hm.aestronglyMeasurable (ae_of_all _ (fun z=>by
      simpa only [Real.norm_eq_abs] using he z))
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi.abs (hg.1.const_mul (B^2)) (ae_of_all _ he)
  rw [integral_const_mul,hg.2,show c*(u-s)+c*(t-u)=c*(t-s) by ring] at h
  exact h

/-- All fixed-time products needed to compose the concrete parametrix
are integrable under the coefficient hypotheses alone. -/
theorem scalarSignedParametrix_composition_integrable
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀u∈Icc 0 T,∀z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s u t x y : ℝ) (hs : 0≤s) (hsu : s<u) (hut : u<t) (ht : t≤T) :
    Integrable (fun z=>scalarSignedParametrix a ((s,u),(x,z))*
      scalarSignedParametrix a ((u,t),(z,y))) := by
  exact (gaussianBoundedKernel_composition_integrable _ (scalarSignedParametrix_measurable a ha)
    T (4*hi) _ (by positivity)
    (mul_nonneg (scalarFrozenLeadingBudget_nonneg lo hi T)
      (gaussianTimeGlobalBudget_pos _ T).le)
    (scalarSignedParametrix_global_gaussian_bound a ha lo hi T hlo hhi hb K hK)
    s u t x y hs hsu hut ht).1

end
end LSV
