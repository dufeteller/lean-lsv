import LSV.PeriodicTestModulus

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
universe u
namespace LSV
noncomputable section

/-- A smooth periodic kernel, with arbitrary Banach-valued output.  No
bounds on its derivatives are assumed: compactness of a period gives them. -/
structure SmoothPeriodicField (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx Ly : ℝ) where
  value : ℝ × ℝ → E
  smooth : ContDiff ℝ ∞ value
  shift_x : ∀ z, value (z+(Lx,0))=value z
  shift_y : ∀ z, value (z+(0,Ly))=value z

namespace SmoothPeriodicField
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Lx Ly : ℝ}

theorem bounded (K : SmoothPeriodicField E Lx Ly) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖K.value z‖ ≤ C := by
  have hp : PeriodicXY (fun z => ‖K.value z‖) Lx Ly := by
    constructor
    · intro y x
      simpa only [Prod.mk_add_mk, add_zero] using congrArg norm (K.shift_x (x,y))
    · intro x y
      simpa only [Prod.mk_add_mk, add_zero] using congrArg norm (K.shift_y (x,y))
  obtain ⟨C,hC,hb⟩ := continuous_periodic_global_bound Lx Ly hLx hLy
    (fun z => ‖K.value z‖) K.smooth.continuous.norm hp
  exact ⟨C,hC,fun z => by simpa only [abs_norm] using hb z⟩

/-- The complete Fréchet derivative inherits both periods. -/
def derivative (K : SmoothPeriodicField E Lx Ly) :
    SmoothPeriodicField ((ℝ × ℝ) →L[ℝ] E) Lx Ly where
  value := fderiv ℝ K.value
  smooth := K.smooth.fderiv_right (by simp)
  shift_x := by
    intro z
    have hh := (K.smooth.differentiable (by simp) (z+(Lx,0))).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (Lx,0))
    have he : (fun w => K.value (w+(Lx,0)))=K.value := funext K.shift_x
    simp only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] at hh
    rw [he] at hh
    exact hh.unique (K.smooth.differentiable (by simp) z).hasFDerivAt
  shift_y := by
    intro z
    have hh := (K.smooth.differentiable (by simp) (z+(0,Ly))).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (0,Ly))
    have he : (fun w => K.value (w+(0,Ly)))=K.value := funext K.shift_y
    simp only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] at hh
    rw [he] at hh
    exact hh.unique (K.smooth.differentiable (by simp) z).hasFDerivAt

/-- Convolution against a finite measure; the measure need not have a density
and its coordinates need not be independent. -/
def mixture (K : SmoothPeriodicField E Lx Ly) (μ : Measure (ℝ × ℝ)) (z : ℝ × ℝ) : E :=
  ∫ u, K.value (z-u) ∂μ

theorem translated_integrable (K : SmoothPeriodicField E Lx Ly)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (z : ℝ × ℝ) : Integrable (fun u => K.value (z-u)) μ := by
  obtain ⟨C,_,hC⟩ := K.bounded hLx hLy
  exact (integrable_const C).mono'
    (K.smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ (fun u => hC (z-u)))

theorem mixture_hasFDerivAt [CompleteSpace E] (K : SmoothPeriodicField E Lx Ly)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (z : ℝ × ℝ) : HasFDerivAt (K.mixture μ) (K.derivative.mixture μ z) z := by
  obtain ⟨C,_,hC⟩ := K.derivative.bounded hLx hLy
  change HasFDerivAt (fun w => ∫ u, K.value (w-u) ∂μ)
    (∫ u, K.derivative.value (z-u) ∂μ) z
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F := fun w u => K.value (w-u)) (F' := fun w u => K.derivative.value (w-u))
    (μ := μ) (x₀ := z)
    (bound := fun _ => C) Filter.univ_mem
  · exact Eventually.of_forall (fun w =>
      (K.smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · exact K.translated_integrable hLx hLy μ z
  · exact (K.derivative.smooth.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun u w _ => hC (w-u))
  · exact integrable_const C
  · apply ae_of_all
    intro u w _
    have hh := (K.smooth.differentiable (by simp) (w-u)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const u)
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq, derivative] using hh

/-- Every order of smoothness follows from repeated differentiation under
the integral, with domination supplied by periodicity. -/
theorem mixture_smooth [CompleteSpace E] (K : SmoothPeriodicField E Lx Ly)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    ContDiff ℝ ∞ (K.mixture μ) := by
  have hall (n : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (Q : SmoothPeriodicField F Lx Ly), ContDiff ℝ n (Q.mixture μ) := by
    induction n with
    | zero =>
      intro F _ _ _ Q
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun z =>
        (Q.mixture_hasFDerivAt hLx hLy μ z).continuousAt))
    | succ n ih =>
      intro F _ _ _ Q
      rw [show ((n+1:ℕ):ℕ∞ω)=(n:ℕ∞ω)+1 by simp, contDiff_succ_iff_fderiv]
      refine ⟨fun z => (Q.mixture_hasFDerivAt hLx hLy μ z).differentiableAt, ?_, ?_⟩
      · simp
      · have he : fderiv ℝ (Q.mixture μ)=Q.derivative.mixture μ :=
          funext (fun z => (Q.mixture_hasFDerivAt hLx hLy μ z).fderiv)
        rw [he]
        exact ih Q.derivative
  exact contDiff_infty.mpr (fun n => hall n K)

theorem mixture_shift_x (K : SmoothPeriodicField E Lx Ly)
    (μ : Measure (ℝ × ℝ)) (z : ℝ × ℝ) : K.mixture μ (z+(Lx,0))=K.mixture μ z := by
  apply integral_congr_ae
  filter_upwards [] with u
  rw [show z+(Lx,0)-u=(z-u)+(Lx,0) by abel, K.shift_x]

theorem mixture_shift_y (K : SmoothPeriodicField E Lx Ly)
    (μ : Measure (ℝ × ℝ)) (z : ℝ × ℝ) : K.mixture μ (z+(0,Ly))=K.mixture μ z := by
  apply integral_congr_ae
  filter_upwards [] with u
  rw [show z+(0,Ly)-u=(z-u)+(0,Ly) by abel, K.shift_y]

end SmoothPeriodicField
end
end LSV
