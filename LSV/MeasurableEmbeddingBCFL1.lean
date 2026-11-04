import LSV.SelectedDensityL1
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

variable {Z Ω : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MeasurableSpace Ω] {e : Z → Ω}

/-- Extension by zero along a measurable embedding. In particular, a
continuous function on a compact cylinder gives a measurable ambient
representative; continuity across the boundary is neither used nor claimed. -/
def embeddedBCF (e : Z → Ω) (f : Z →ᵇ ℝ) : Ω → ℝ :=
  Function.extend e f (fun _ => 0)

theorem embeddedBCF_measurable (he : MeasurableEmbedding e) (f : Z →ᵇ ℝ) :
    Measurable (embeddedBCF e f) :=
  he.measurable_extend f.continuous.measurable measurable_const

theorem embeddedBCF_at (he : MeasurableEmbedding e) (f : Z →ᵇ ℝ) (z : Z) :
    embeddedBCF e f (e z) = f z :=
  he.injective.extend_apply _ _ _

theorem embeddedBCF_abs_le (he : MeasurableEmbedding e) (f : Z →ᵇ ℝ) (x : Ω) :
    |embeddedBCF e f x| ≤ ‖f‖ := by
  by_cases hx : ∃ z, e z=x
  · obtain ⟨z,rfl⟩ := hx
    rw [embeddedBCF_at he]
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z
  · rw [embeddedBCF,Function.extend_apply' _ _ _ hx]
    simpa only [abs_zero] using norm_nonneg f

theorem embeddedBCF_sub_abs_le (he : MeasurableEmbedding e)
    (f g : Z →ᵇ ℝ) (x : Ω) :
    |embeddedBCF e f x-embeddedBCF e g x| ≤ dist f g := by
  by_cases hx : ∃ z, e z=x
  · obtain ⟨z,rfl⟩ := hx
    rw [embeddedBCF_at he,embeddedBCF_at he]
    simpa only [Real.dist_eq] using (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) z)
  · rw [embeddedBCF,embeddedBCF,Function.extend_apply' _ _ _ hx,
      Function.extend_apply' _ _ _ hx]
    simpa only [sub_self,abs_zero] using dist_nonneg (x := f) (y := g)

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem embeddedBCF_integrable (he : MeasurableEmbedding e) (f : Z →ᵇ ℝ) :
    Integrable (embeddedBCF e f) μ := by
  apply (integrable_const ‖f‖).mono' (embeddedBCF_measurable he f).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using embeddedBCF_abs_le he f x)

def embeddedBCFtoL1 (he : MeasurableEmbedding e) (f : Z →ᵇ ℝ) : Lp ℝ 1 μ :=
  (embeddedBCF_integrable μ he f).toL1 (embeddedBCF e f)

theorem embeddedBCFtoL1_representative (he : MeasurableEmbedding e) (f : Z →ᵇ ℝ) :
    embeddedBCFtoL1 μ he f =ᵐ[μ] embeddedBCF e f :=
  (embeddedBCF_integrable μ he f).coeFn_toL1

theorem embeddedBCFtoL1_dist_le (he : MeasurableEmbedding e) (f g : Z →ᵇ ℝ) :
    dist (embeddedBCFtoL1 μ he f) (embeddedBCFtoL1 μ he g) ≤ μ.real univ*dist f g := by
  unfold embeddedBCFtoL1
  rw [actual_toL1_distance]
  have hb := integral_mono ((embeddedBCF_integrable μ he f).sub
    (embeddedBCF_integrable μ he g)).abs (integrable_const (dist f g))
    (embeddedBCF_sub_abs_le he f g)
  simpa only [integral_const,smul_eq_mul,Pi.sub_apply] using hb

theorem embeddedBCFtoL1_lipschitz (he : MeasurableEmbedding e) :
    LipschitzWith ⟨μ.real univ,measureReal_nonneg⟩ (embeddedBCFtoL1 μ he) := by
  apply LipschitzWith.of_dist_le_mul
  exact embeddedBCFtoL1_dist_le μ he

/-- The compact family of actual convolutions on a compact subspace remains
compact in the ambient restricted L1 space under extension. -/
theorem embeddedBCFtoL1_compact_image (he : MeasurableEmbedding e)
    (K : Set (Z →ᵇ ℝ)) (hK : IsCompact K) :
    IsCompact (embeddedBCFtoL1 μ he '' K) :=
  hK.image (embeddedBCFtoL1_lipschitz μ he).continuous

end
end LSV
