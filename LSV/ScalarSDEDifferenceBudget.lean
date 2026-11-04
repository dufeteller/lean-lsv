import LSV.ScalarItoSolution

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}

/-- Cancellation of the common initial value precedes every L2 estimate.
Neither initial position is required to be integrable. -/
theorem scalarSolution_difference_identity
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (t : Icc (0:ℝ) d.T) :
    (fun ω => X ω t-Y ω t)=ᵐ[μ](fun ω =>
      (d.scalarPathCompensated hT.le t (X ω)-d.scalarPathCompensated hT.le t (Y ω))-
      (d.scalarPathBracket hT.le t (X ω)-d.scalarPathBracket hT.le t (Y ω))/2) := by
  filter_upwards [h0] with ω hω
  simp only [scalarPathCompensated,hω]
  ring

theorem IsScalarItoSolution.difference_memLp
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (t : Icc (0:ℝ) d.T) : MemLp (fun ω => X ω t-Y ω t) 2 μ := by
  have hm := (hX.integral.integral_memLp t).sub (hY.integral.integral_memLp t)
  have hb := ((hX.bracket_memLp t).sub (hY.bracket_memLp t)).mul_const (1/2:ℝ)
  apply (memLp_congr_ae (scalarSolution_difference_identity (hT:=hT) h0 t)).mpr
  simpa only [Pi.sub_def,div_eq_mul_inv,one_mul] using hm.sub hb

theorem IsScalarItoSolution.martingale_difference_budget
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(d.scalarPathCompensated hT.le t (X ω)-d.scalarPathCompensated hT.le t (Y ω))^2 ∂μ)
      ≤(2*Real.sqrt d.amax)^2*d.T := by
  rw [hX.integral.difference_isometry (hT:=hT) hY.integral hW hQ hW2 t]
  have hm := hX.integral.integrand_measurable.sub hY.integral.integrand_measurable
  have hb (s ω) : |d.scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω)|
      ≤2*Real.sqrt d.amax := by
    have h := (abs_sub _ _).trans (add_le_add (d.scalarDiffusionReal_bound hT.le s (X ω))
      (d.scalarDiffusionReal_bound hT.le s (Y ω)))
    linarith
  have he := integral_mono (bounded_time_law_square_integrable μ t.1 t.2.1 _ hm _ hb)
    (integrable_const ((2*Real.sqrt d.amax)^2*t.1))
    (fun ω => (bounded_time_square_bounds t.1 t.2.1 _ hm _ hb ω).2)
  simp only [integral_const,probReal_univ,one_smul] at he
  exact he.trans (mul_le_mul_of_nonneg_left t.2.2 (sq_nonneg _))

/-- A bound for the mean square difference, independent of the common
initial law, even if that law has no moments. -/
theorem IsScalarItoSolution.difference_budget
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,(X ω t-Y ω t)^2 ∂μ)≤2*(2*Real.sqrt d.amax)^2*d.T+2*(d.T*d.amax)^2 := by
  have hm := ((hX.integral.integral_memLp t).sub (hY.integral.integral_memLp t)).integrable_sq
  have he := integral_mono_ae (hX.difference_memLp (hT:=hT) hY h0 t).integrable_sq
    ((hm.const_mul 2).add (integrable_const (2*(d.T*d.amax)^2))) (by
      filter_upwards [scalarSolution_difference_identity (hT:=hT) h0 t] with ω hω
      change (X ω t-Y ω t)^2≤
        2*(d.scalarPathCompensated hT.le t (X ω)-d.scalarPathCompensated hT.le t (Y ω))^2+2*(d.T*d.amax)^2
      have hb := (abs_sub _ _).trans (add_le_add (d.scalarPathBracket_bound hT.le t (X ω))
        (d.scalarPathBracket_bound hT.le t (Y ω)))
      have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hs
      rw [hω]
      have haux (m b c : ℝ) (hh : b^2≤(c+c)^2) : (m-b/2)^2≤2*m^2+2*c^2 := by
        nlinarith [sq_nonneg (m+b/2)]
      exact haux _ _ _ hs)
  simp only [Pi.add_apply,Pi.sub_apply] at he hm
  rw [integral_add (hm.const_mul 2) (integrable_const _),integral_const_mul] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  have hb := hX.martingale_difference_budget (hT:=hT) hY hW hQ hW2 t
  linarith

/-- The error is defined at real times by clamping, so time measurability
and Gronwall do not require a continuous mean-square representative. -/
def scalarSolutionError (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)) (s : ℝ) : ℝ :=
  ∫ ω,(X ω (scalarTimeClamp d.T hT s)-Y ω (scalarTimeClamp d.T hT s))^2 ∂μ

theorem scalarSolutionError_measurable
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y) :
    Measurable (d.scalarSolutionError hT.le μ X Y) :=
  ((hX.position_measurable.sub hY.position_measurable).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem scalarSolutionError_at_time (t : Icc (0:ℝ) d.T) :
    d.scalarSolutionError hT.le μ X Y t.1=∫ ω,(X ω t-Y ω t)^2 ∂μ := by
  have he : scalarTimeClamp d.T hT.le t.1=t := Subtype.ext (scalarTimeClamp_value d.T hT.le t.1 t.2)
  simp only [scalarSolutionError,he]

/-- Time-law square integrability is derived from the SDE and bounded
coefficients; it is not an additional solution hypothesis. -/
theorem IsScalarItoSolution.difference_product_integrable
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (t : ℝ) :
    Integrable (fun p : ℝ × Ω =>
      (X p.2 (scalarTimeClamp d.T hT.le p.1)-Y p.2 (scalarTimeClamp d.T hT.le p.1))^2)
      ((volume.restrict (Ioc 0 t)).prod μ) := by
  apply (integrable_prod_iff
    ((hX.position_measurable.sub hY.position_measurable).pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun s => (hX.difference_memLp (hT:=hT) hY h0 (scalarTimeClamp d.T hT.le s)).integrable_sq),?_⟩
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_sq]
  apply (integrable_const (2*(2*Real.sqrt d.amax)^2*d.T+2*(d.T*d.amax)^2)).mono'
    (scalarSolutionError_measurable (hT:=hT) hX hY).aestronglyMeasurable
  exact ae_of_all _ (fun s => by
    change ‖∫ ω,(X ω (scalarTimeClamp d.T hT.le s)-Y ω (scalarTimeClamp d.T hT.le s))^2 ∂μ‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact hX.difference_budget (hT:=hT) hY hW hQ hW2 h0 (scalarTimeClamp d.T hT.le s))

end OriginalLSVCoefficientValues
end
end LSV
