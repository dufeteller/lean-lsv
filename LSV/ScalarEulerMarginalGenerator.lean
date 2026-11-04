import LSV.ScalarEulerOneStepGenerator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Integration through the concrete Euler transition, for a bounded test.
The initial probability law is arbitrary and need not have moments. -/
theorem scalarEulerLaw_integral_succ (d : OriginalLSVCoefficientValues)
    (h : ℝ) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (B : ℝ) (hB : ∀ x,|φ x|≤B) :
    (∫ y,φ y ∂(d.scalarEulerLaw h μ₀ (n+1) : Measure ℝ))=
      ∫ x,(∫ y,φ y ∂d.scalarEulerKernel ((n:ℝ)*h) h x)
        ∂(d.scalarEulerLaw h μ₀ n : Measure ℝ) := by
  rw [d.scalarEulerLaw_succ]
  have hi : Integrable φ (d.scalarEulerKernel ((n:ℝ)*h) h ∘ₘ
      (d.scalarEulerLaw h μ₀ n : Measure ℝ)) :=
    Integrable.mono' (integrable_const B) hφ.aestronglyMeasurable
      (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hB x))
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hi

/-- Quantitative weak equation for one step of the actual Euler marginal law. -/
theorem scalarEulerLaw_generator_step (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (hT : h≤d.T) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (B₀ B₂ B₃ : ℝ)
    (hB₀ : ∀ x,|φ x|≤B₀)
    (hB₂ : ∀ x,|iteratedDeriv 2 φ x|≤B₂)
    (hB₃ : ∀ x,|iteratedDeriv 3 φ x|≤B₃) :
    |(∫ y,φ y ∂(d.scalarEulerLaw h μ₀ (n+1) : Measure ℝ))-
      (∫ x,φ x ∂(d.scalarEulerLaw h μ₀ n : Measure ℝ))-
      (∫ x,(h*d.scalarEulerVariance ((n:ℝ)*h) h x)/2*
        (iteratedDeriv 2 φ x-deriv φ x) ∂(d.scalarEulerLaw h μ₀ n : Measure ℝ))|≤
      h*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+
        B₂*d.amax^2*h/8) := by
  let μ : Measure ℝ := (d.scalarEulerLaw h μ₀ n : Measure ℝ)
  let K : ℝ → ℝ := fun x=>∫ y,φ y ∂d.scalarEulerKernel ((n:ℝ)*h) h x
  let G : ℝ → ℝ := fun x=>(h*d.scalarEulerVariance ((n:ℝ)*h) h x)/2*
    (iteratedDeriv 2 φ x-deriv φ x)
  let F : ℝ → ℝ := fun x=>K x-φ x-G x
  let E := h*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+B₂*d.amax^2*h/8)
  have hφm := hφ.continuous.measurable
  have hd1 : Measurable (deriv φ) := by
    simpa using (ContDiff.continuous_iteratedDeriv 1 hφ (by norm_num)).measurable
  have hd2 := (ContDiff.continuous_iteratedDeriv 2 hφ (by norm_num)).measurable
  have hv := d.scalarEulerVariance_measurable ((n:ℝ)*h) h
  have hKm : StronglyMeasurable K := hφm.stronglyMeasurable.integral_kernel
  have hGm : Measurable G := by dsimp [G]; fun_prop
  have hFm : Measurable F := hKm.measurable.sub hφm |>.sub hGm
  have hKbound (x : ℝ) : |K x|≤B₀ := by
    have he := norm_integral_le_of_norm_le_const (f:=φ) (C:=B₀)
      (μ:=d.scalarEulerKernel ((n:ℝ)*h) h x)
      (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using hB₀ y))
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using he
  have hFbound (x : ℝ) : |F x|≤E :=
    d.scalarEulerKernel_generator_defect ((n:ℝ)*h) h hh hT x φ hφ B₂ B₃ hB₂ hB₃
  have hiK : Integrable K μ := Integrable.mono' (integrable_const B₀)
    hKm.aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hKbound x))
  have hiφ : Integrable φ μ := Integrable.mono' (integrable_const B₀)
    hφm.aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hB₀ x))
  have hiF : Integrable F μ := Integrable.mono' (integrable_const E)
    hFm.aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hFbound x))
  have hiG : Integrable G μ := by
    convert (hiK.sub hiφ).sub hiF using 1
    funext x
    dsimp [F]
    ring
  have hsub : Integrable (fun x=>K x-φ x) μ := hiK.sub hiφ
  have he : (∫ x,F x ∂μ)=(∫ x,K x ∂μ)-(∫ x,φ x ∂μ)-(∫ x,G x ∂μ) := by
    dsimp only [F]
    rw [integral_sub hsub hiG,integral_sub hiK hiφ]
  have hb := norm_integral_le_of_norm_le_const (μ:=μ) (f:=F) (C:=E)
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hFbound x))
  simp only [Real.norm_eq_abs,probReal_univ,mul_one] at hb
  rw [d.scalarEulerLaw_integral_succ h μ₀ n φ hφm B₀ hB₀]
  change |(∫ x,K x ∂μ)-(∫ x,φ x ∂μ)-(∫ x,G x ∂μ)|≤E
  rw [← he]
  exact hb

/-- Telescoping yields the weak marginal equation with a vanishing global
error. This statement concerns the same law constructed by Ionescu--Tulcea. -/
theorem scalarEulerLaw_generator_sum (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (hT : h≤d.T) (μ₀ : ProbabilityMeasure ℝ)
    (n : ℕ) (hnT : (n:ℝ)*h≤d.T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (B₀ B₂ B₃ : ℝ)
    (hB₀ : ∀ x,|φ x|≤B₀)
    (hB₂ : ∀ x,|iteratedDeriv 2 φ x|≤B₂)
    (hB₃ : ∀ x,|iteratedDeriv 3 φ x|≤B₃) :
    |(∫ y,φ y ∂(d.scalarEulerLaw h μ₀ n : Measure ℝ))-(∫ x,φ x ∂(μ₀ : Measure ℝ))-
      ∑ k∈Finset.range n,(∫ x,(h*d.scalarEulerVariance ((k:ℝ)*h) h x)/2*
        (iteratedDeriv 2 φ x-deriv φ x) ∂(d.scalarEulerLaw h μ₀ k : Measure ℝ))|≤
      d.T*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+
        B₂*d.amax^2*h/8) := by
  let m : ℕ → ℝ := fun k=>∫ x,φ x ∂(d.scalarEulerLaw h μ₀ k : Measure ℝ)
  let g : ℕ → ℝ := fun k=>∫ x,(h*d.scalarEulerVariance ((k:ℝ)*h) h x)/2*
    (iteratedDeriv 2 φ x-deriv φ x) ∂(d.scalarEulerLaw h μ₀ k : Measure ℝ)
  let E := 2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+B₂*d.amax^2*h/8
  have hB₂0 : 0≤B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hB₃0 : 0≤B₃ := (abs_nonneg _).trans (hB₃ 0)
  have hE : 0≤E := by dsimp [E]; positivity
  have hm0 : m 0=∫ x,φ x ∂(μ₀ : Measure ℝ) := by simp [m,d.scalarEulerLaw_zero]
  have he : (∑ k∈Finset.range n,(m (k+1)-m k-g k))=m n-m 0-∑ k∈Finset.range n,g k := by
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub]
  rw [← hm0]
  change |m n-m 0-∑ k∈Finset.range n,g k|≤d.T*E
  rw [← he]
  calc _ ≤ ∑ k∈Finset.range n,|m (k+1)-m k-g k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k∈Finset.range n,h*E := Finset.sum_le_sum (fun k _=>
      d.scalarEulerLaw_generator_step h hh hT μ₀ k φ hφ B₀ B₂ B₃ hB₀ hB₂ hB₃)
    _ = ((n:ℝ)*h)*E := by simp [mul_assoc]
    _ ≤ d.T*E := mul_le_mul_of_nonneg_right hnT hE

end OriginalLSVCoefficientValues
end
end LSV
