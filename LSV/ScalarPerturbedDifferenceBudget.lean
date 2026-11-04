import LSV.ScalarVarianceReplacement
import LSV.ScalarSDEDifferenceBudget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
  {a' : ℝ × ℝ → ℝ} {ham : Measurable a'}
  {hab : ∀ t∈Icc 0 d.T,∀ x,d.amin≤a' (t,x) ∧ a' (t,x)≤d.amax}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}

local notation "dA" => d.withScalarVariance a' ham hab

/-- Exact difference identity for two variances and two initial values.
Neither individual initial position needs an integrable moment. -/
theorem scalarPerturbed_difference_identity (t : Icc (0:ℝ) d.T) (ω : Ω) :
    X ω t-Y ω t=(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)+
      ((dA).scalarPathCompensated hT.le t (X ω)-d.scalarPathCompensated hT.le t (Y ω))-
      ((dA).scalarPathBracket hT.le t (X ω)-d.scalarPathBracket hT.le t (Y ω))/2 := by
  dsimp only [scalarPathCompensated,withScalarVariance]
  ring

theorem scalarPerturbed_difference_memLp
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (t : Icc (0:ℝ) d.T) : MemLp (fun ω => X ω t-Y ω t) 2 μ := by
  have hm := (hX.integral.integral_memLp t).sub (hY.integral.integral_memLp t)
  have hb := ((hX.bracket_memLp t).sub (hY.bracket_memLp t)).mul_const (1/2:ℝ)
  have hh := (h0.add hm).sub hb
  apply hh.ae_eq
  exact ae_of_all _ (fun ω => by
    simpa only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,div_eq_mul_inv,one_mul] using
      (scalarPerturbed_difference_identity (d:=d) (a':=a') (ham:=ham) (hab:=hab) (hT:=hT) t ω).symm)

theorem scalarPerturbed_martingale_budget
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ ω,((dA).scalarPathCompensated hT.le t (X ω)-d.scalarPathCompensated hT.le t (Y ω))^2 ∂μ)
      ≤(2*Real.sqrt d.amax)^2*d.T := by
  have hIX : d.IsUniformGridItoIntegral hT.le μ ℱ W
      (fun s ω => (dA).scalarDiffusionReal hT.le s (X ω))
      (fun t ω => (dA).scalarPathCompensated hT.le t (X ω)) :=
    ⟨hX.integral.integrand_measurable,hX.integral.integrand_bounded,
      hX.integral.integral_memLp,hX.integral.approximation⟩
  rw [hIX.difference_isometry (hT:=hT) hY.integral hW hQ hW2 t]
  have hm := hX.integral.integrand_measurable.sub hY.integral.integrand_measurable
  have hb (s ω) : |(dA).scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω)|
      ≤2*Real.sqrt d.amax := by
    have h := (abs_sub _ _).trans (add_le_add ((dA).scalarDiffusionReal_bound hT.le s (X ω))
      (d.scalarDiffusionReal_bound hT.le s (Y ω)))
    change |(dA).scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω)|≤
      Real.sqrt d.amax+Real.sqrt d.amax at h
    linarith
  have he := integral_mono (bounded_time_law_square_integrable μ t.1 t.2.1 _ hm _ hb)
    (integrable_const ((2*Real.sqrt d.amax)^2*t.1))
    (fun ω => (bounded_time_square_bounds t.1 t.2.1 _ hm _ hb ω).2)
  simp only [integral_const,probReal_univ,one_smul] at he
  exact he.trans (mul_le_mul_of_nonneg_left t.2.2 (sq_nonneg _))

/-- A uniform coarse budget derived from the SDE. It supplies the boundedness
needed by measurable Gronwall, so no such bound is assumed. -/
theorem scalarPerturbed_difference_budget
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(X ω t-Y ω t)^2 ∂μ)≤
      3*(∫ ω,(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
      3*(2*Real.sqrt d.amax)^2*d.T+3*(d.T*d.amax)^2 := by
  let I := fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩
  let M := fun ω => (dA).scalarPathCompensated hT.le t (X ω)-d.scalarPathCompensated hT.le t (Y ω)
  have hM : Integrable (fun ω => (M ω)^2) μ :=
    ((hX.integral.integral_memLp t).sub (hY.integral.integral_memLp t)).integrable_sq
  have hI : Integrable (fun ω => (I ω)^2) μ := h0.integrable_sq
  have he := integral_mono (scalarPerturbed_difference_memLp (hT:=hT) hX hY h0 t).integrable_sq
    (((hI.const_mul 3).add (hM.const_mul 3)).add (integrable_const (3*(d.T*d.amax)^2)))
    (fun ω => by
      change (X ω t-Y ω t)^2≤3*(I ω)^2+3*(M ω)^2+3*(d.T*d.amax)^2
      rw [scalarPerturbed_difference_identity (d:=d) (a':=a') (ham:=ham) (hab:=hab) (hT:=hT) t ω]
      have hb := (abs_sub _ _).trans (add_le_add ((dA).scalarPathBracket_bound hT.le t (X ω))
        (d.scalarPathBracket_bound hT.le t (Y ω)))
      have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hs
      change ((dA).scalarPathBracket hT.le t (X ω)-d.scalarPathBracket hT.le t (Y ω))^2≤
        (d.T*d.amax+d.T*d.amax)^2 at hs
      have hi (a b c r : ℝ) (hc : c^2≤(r+r)^2) :
          (a+b-c/2)^2≤3*a^2+3*b^2+3*r^2 := by
        nlinarith [sq_nonneg (a-b),sq_nonneg (a+c/2),sq_nonneg (b+c/2)]
      exact hi (I ω) (M ω) _ _ hs)
  simp only [Pi.add_apply] at he
  rw [integral_add (f:=fun ω => 3*(I ω)^2+3*(M ω)^2) (g:=fun _ => 3*(d.T*d.amax)^2)
      ((hI.const_mul 3).add (hM.const_mul 3)) (integrable_const _),
    integral_add (hI.const_mul 3) (hM.const_mul 3),integral_const_mul,integral_const_mul] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  have hm := scalarPerturbed_martingale_budget (hT:=hT) hX hY hW hQ hW2 t
  dsimp only [I,M] at he
  linarith

theorem scalarPerturbed_error_measurable
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y) :
    Measurable (d.scalarSolutionError hT.le μ X Y) :=
  ((hX.position_measurable.sub hY.position_measurable).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem scalarPerturbed_difference_product_integrable
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (t : ℝ) :
    Integrable (fun p : ℝ × Ω =>
      (X p.2 (scalarTimeClamp d.T hT.le p.1)-Y p.2 (scalarTimeClamp d.T hT.le p.1))^2)
      ((volume.restrict (Ioc 0 t)).prod μ) := by
  apply (integrable_prod_iff
    ((hX.position_measurable.sub hY.position_measurable).pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun s => (scalarPerturbed_difference_memLp (hT:=hT) hX hY h0
    (scalarTimeClamp d.T hT.le s)).integrable_sq),?_⟩
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_sq]
  apply (integrable_const (3*(∫ ω,(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
    3*(2*Real.sqrt d.amax)^2*d.T+3*(d.T*d.amax)^2)).mono'
    (scalarPerturbed_error_measurable (hT:=hT) hX hY).aestronglyMeasurable
  exact ae_of_all _ (fun s => by
    change ‖∫ ω,(X ω (scalarTimeClamp d.T hT.le s)-Y ω (scalarTimeClamp d.T hT.le s))^2 ∂μ‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact scalarPerturbed_difference_budget (hT:=hT) hX hY hW hQ hW2 h0 (scalarTimeClamp d.T hT.le s))

end OriginalLSVCoefficientValues
end
end LSV
