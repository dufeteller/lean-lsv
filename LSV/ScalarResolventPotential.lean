import LSV.ScalarResolventGreen

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Resolvent of an arbitrary probability law, including singular ones. -/
def scalarResolventPotential (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  ∫ y, scalarResolventKernel (x-y) ∂(μ : Measure ℝ)

theorem scalarResolventKernel_slice_integrable (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    Integrable (fun y => scalarResolventKernel (x-y)) (μ : Measure ℝ) := by
  apply (integrable_const (1/2 : ℝ)).mono'
    (scalarResolventKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact ae_of_all _ (fun y => by
    change ‖scalarResolventKernel (x-y)‖ ≤ 1/2
    rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds _).1]
    exact (scalarResolventKernel_bounds _).2)

theorem scalarResolventPotential_bounds (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    0 ≤ scalarResolventPotential μ x ∧ scalarResolventPotential μ x ≤ 1/2 := by
  refine ⟨integral_nonneg (fun y => (scalarResolventKernel_bounds _).1), ?_⟩
  have hh := integral_mono (scalarResolventKernel_slice_integrable μ x)
    (integrable_const (1/2 : ℝ)) (fun y => (scalarResolventKernel_bounds (x-y)).2)
  simpa [scalarResolventPotential] using hh

theorem scalarResolventPotential_continuous (μ : ProbabilityMeasure ℝ) :
    Continuous (scalarResolventPotential μ) := by
  apply continuous_of_dominated (bound := fun _ => (1/2 : ℝ))
  · intro x
    exact (scalarResolventKernel_slice_integrable μ x).aestronglyMeasurable
  · intro x
    exact ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds _).1]
      exact (scalarResolventKernel_bounds _).2)
  · exact integrable_const _
  · exact ae_of_all _ (fun y =>
      scalarResolventKernel_continuous.comp (continuous_id.sub continuous_const))

/-- The convolution really solves (1 - d²/dx²)u = μ in distributions.
The Fubini integrability is proved from the compact test and the bounded
kernel; it is not an extra hypothesis on μ. -/
theorem scalarResolventPotential_green (μ : ProbabilityMeasure ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, scalarResolventPotential μ x * (φ x - deriv (deriv φ) x)) =
      ∫ x, φ x ∂(μ : Measure ℝ) := by
  let G := fun x => φ x - deriv (deriv φ) x
  have hφ₁ : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hφ₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := hφ₁.deriv'
  have hGc : Continuous G := hφ.continuous.sub hφ₂.continuous
  have hGk : HasCompactSupport G := hk.sub hk.deriv.deriv
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGk
  let F := fun z : ℝ × ℝ => scalarResolventKernel (z.1-z.2) * G z.1
  have hFc : Continuous F :=
    (scalarResolventKernel_continuous.comp (continuous_fst.sub continuous_snd)).mul
      (hGc.comp continuous_fst)
  have hFi : Integrable F (volume.prod (μ : Measure ℝ)) := by
    apply ((hGi.norm.const_mul (1/2)).comp_fst (μ : Measure ℝ)).mono' hFc.aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      change ‖scalarResolventKernel (z.1-z.2) * G z.1‖ ≤ (1/2)*‖G z.1‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds _).1]
      exact mul_le_mul_of_nonneg_right (scalarResolventKernel_bounds _).2 (norm_nonneg _))
  calc
    (∫ x, scalarResolventPotential μ x * G x) =
        ∫ x, ∫ y, scalarResolventKernel (x-y) * G x ∂(μ : Measure ℝ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => (integral_mul_const (G x) _).symm)
    _ = ∫ y, (∫ x, scalarResolventKernel (x-y) * G x) ∂(μ : Measure ℝ) :=
      integral_integral_swap hFi
    _ = ∫ y, φ y ∂(μ : Measure ℝ) := by
      apply integral_congr_ae
      exact ae_of_all _ (scalarResolventKernel_green φ hφ hk)

end
end LSV
