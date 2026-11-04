import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LSV.Classical.EventualCompactApproximation
import LSV.Classical.WeakSpaceTimeMollification

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The compactly localized convolution of an actual probability law. -/
def localizedLawConvolution (χ K : ℝ×ℝ→ℝ) (μ : ProbabilityMeasure (ℝ×ℝ))
    (z : ℝ×ℝ) : ℝ := ∫ y,χ y*K (z-y) ∂(μ : Measure (ℝ×ℝ))

theorem localizedLawConvolution_integrable (χ K : ℝ×ℝ→ℝ)
    (hχ : Measurable χ) (hK : Measurable K) (B C : ℝ)
    (hB : 0≤B) (hb : ∀ y,|χ y|≤B) (hc : ∀ y,|K y|≤C)
    (μ : ProbabilityMeasure (ℝ×ℝ)) (z : ℝ×ℝ) :
    Integrable (fun y=>χ y*K (z-y)) (μ : Measure (ℝ×ℝ)) := by
  apply (integrable_const (B*C)).mono'
    (hχ.mul (hK.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  exact ae_of_all _ (fun y=>by
    change |χ y*K (z-y)|≤B*C
    rw [abs_mul]
    exact mul_le_mul (hb y) (hc _) (abs_nonneg _) hB)

theorem localizedLawConvolution_abs_le (χ K : ℝ×ℝ→ℝ) (B C : ℝ)
    (hB : 0≤B) (hb : ∀ y,|χ y|≤B) (hc : ∀ y,|K y|≤C)
    (μ : ProbabilityMeasure (ℝ×ℝ)) (z : ℝ×ℝ) :
    |localizedLawConvolution χ K μ z|≤B*C := by
  have hh:=norm_integral_le_of_norm_le_const (μ:=(μ : Measure (ℝ×ℝ)))
    (f:=fun y=>χ y*K (z-y)) (C:=B*C) (ae_of_all _ (fun y=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hb y) (hc _) (abs_nonneg _) hB))
  simpa [Real.norm_eq_abs,localizedLawConvolution,Measure.real] using hh

theorem localizedLawConvolution_spatial_bound (χ K : ℝ×ℝ→ℝ)
    (hχ : Measurable χ) (hK : Measurable K) (B C : ℝ)
    (hB : 0≤B) (hb : ∀ y,|χ y|≤B) (hc : ∀ y,|K y|≤C)
    (A : ℝ≥0) (hA : LipschitzWith A K) (μ : ProbabilityMeasure (ℝ×ℝ))
    (z w : ℝ×ℝ) :
    |localizedLawConvolution χ K μ z-localizedLawConvolution χ K μ w|≤
      B*A*dist z w := by
  have hi1:=localizedLawConvolution_integrable χ K hχ hK B C hB hb hc μ z
  have hi2:=localizedLawConvolution_integrable χ K hχ hK B C hB hb hc μ w
  have hh:=norm_integral_le_of_norm_le_const (μ:=(μ : Measure (ℝ×ℝ)))
    (f:=fun y=>χ y*K (z-y)-χ y*K (w-y)) (C:=B*A*dist z w) (ae_of_all _ (fun y=>by
      rw [Real.norm_eq_abs,←mul_sub,abs_mul]
      have hk:=hA.dist_le_mul (z-y) (w-y)
      rw [dist_sub_right,Real.dist_eq] at hk
      calc
        |χ y| * |K (z-y)-K (w-y)|≤B*((A:ℝ)*dist z w):=
          mul_le_mul (hb y) hk (abs_nonneg _) hB
        _=B*A*dist z w:=by ring))
  rw [integral_sub hi1 hi2] at hh
  simpa [Real.norm_eq_abs,localizedLawConvolution,Measure.real] using hh

/-- Boundedness and a global Lipschitz constant are derived from smooth
compact support, and therefore apply to the concrete convolution kernels. -/
theorem smooth_compact_spatial_bounded_lipschitz (f : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℝ,0≤B ∧ (∀ z,|f z|≤B) ∧ ∃ K : ℝ≥0,LipschitzWith K f := by
  obtain ⟨B,hB⟩:=hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C,hC⟩:=(show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
  refine ⟨max B 0,le_max_right _ _,fun z=>(hB z).trans (le_max_left _ _),
    ⟨max C 0,le_max_right _ _⟩,?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp))
  intro z
  exact NNReal.coe_le_coe.mp ((hC z).trans (le_max_left _ _))

/-- Uniform spatial Lipschitz control and a time bound at each fixed spatial
point imply joint equicontinuity. The time constants need not be uniform in
space: the compactness argument does not hide such a stronger assumption. -/
theorem equicontinuous_of_time_spatial_bounds {ι E : Type*} [PseudoMetricSpace E]
    (δ T : ℝ) (F : ι→(Icc δ T)×E→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ i t x y,|F i (t,x)-F i (t,y)|≤B*dist x y)
    (ht : ∀ x,∃ A : ℝ,0≤A ∧ ∀ i s t,
      |F i (s,x)-F i (t,x)|≤A*|(s:ℝ)-(t:ℝ)|) : Equicontinuous F := by
  intro z
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨A,hA,htA⟩:=ht z.2
  refine ⟨ε/(A+B+1),div_pos hε (by linarith),?_⟩
  intro w hw i
  have hd:= (lt_div_iff₀ (by linarith : 0<A+B+1)).mp hw
  have htime : |(z.1:ℝ)-(w.1:ℝ)|≤dist w z := by
    simpa only [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,abs_sub_comm] using
      (le_max_left (dist w.1 z.1) (dist w.2 z.2))
  have hspace : dist z.2 w.2≤dist w z := by
    simpa only [Prod.dist_eq,dist_comm] using (le_max_right (dist w.1 z.1) (dist w.2 z.2))
  have hh:=abs_sub_le (F i z) (F i (w.1,z.2)) (F i w)
  have h1:=(htA i z.1 w.1).trans (mul_le_mul_of_nonneg_left htime hA)
  have h2:=(hs i w.1 z.2 w.2).trans (mul_le_mul_of_nonneg_left hspace hB)
  change |F i z-F i w|<ε
  nlinarith [dist_nonneg (x:=w) (y:=z)]

end
end LSV
