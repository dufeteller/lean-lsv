import LSV.Classical.WholeSpaceGaussianOccupationContraction
import LSV.MixedFluxConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Real square roots extend by zero to the negative half-line, so their
square difference is still controlled by the difference of the arguments. -/
theorem sqrt_difference_square_le_abs (a b : ℝ) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ |a-b| := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact sqrt_difference_square_le a b ha hb
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hb), sub_zero, Real.sq_sqrt ha]
      exact (by linarith [le_abs_self (a-b)] : a ≤ |a-b|)
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ha), zero_sub, neg_sq]
    by_cases hb : 0 ≤ b
    · rw [Real.sq_sqrt hb]
      linarith [neg_le_abs (a-b)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hb)]
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using abs_nonneg (a-b)

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The actual square-root diffusion residual before exit is controlled by
the clipping budget of the original occupation measure, uniformly in the
smoothing parameter and exit radius. No inverse-variance estimate is used. -/
theorem timeGaussianKilledOccupation_diffusion_residual
    (ε : ℝ) (hε : 0<ε)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (hd : ∀s:Icc (0:ℝ) d.T, planarKilledLaw d.T P R s ≤
      (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ)))
    (t : Icc (0:ℝ) d.T) (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (K : ℝ) (hK : 0≤K) (c : ℝ) :
    let F := C.timeGaussianCoefficient ε f
    let E := fun w => (Real.sqrt (F w+c)-Real.sqrt (clip K (F w)+c))^2
    Integrable E (planarKilledOccupation d.T hT.le P R t) ∧
      (∫w, E w ∂planarKilledOccupation d.T hT.le P R t) ≤
        ∫w, |f w-clip K (f w)|
          ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  dsimp only
  let F := C.timeGaussianCoefficient ε f
  let E := fun w => (Real.sqrt (F w+c)-Real.sqrt (clip K (F w)+c))^2
  have hm : Measurable F := C.timeGaussianCoefficient_measurable ε f hf
  have hE : Measurable E :=
    ((hm.add_const c).sqrt.sub
      ((((continuous_clip K).measurable.comp hm).add_const c).sqrt)).pow_const 2
  obtain ⟨hclip, hbudget⟩ := C.timeGaussianKilledOccupation_clip_error ε hε P R hd t f hf hi K hK
  have hbound (w) : E w ≤ |F w-clip K (F w)| := by
    simpa only [E, add_sub_add_right_eq_sub] using
      sqrt_difference_square_le_abs (F w+c) (clip K (F w)+c)
  have hEi : Integrable E (planarKilledOccupation d.T hT.le P R t) :=
    hclip.mono' hE.aestronglyMeasurable (ae_of_all _ (fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound w))
  exact ⟨hEi, (integral_mono_ae hEi hclip (ae_of_all _ hbound)).trans hbudget⟩

/-- A single threshold controls the diffusion residual energy for every
regularization, exit radius and dominated path law. The additive covariance
correction may vary too (in particular it may equal the heat parameter). -/
theorem timeGaussianKilledOccupation_uniform_diffusion_residual
    (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ),
      (∀s:Icc (0:ℝ) d.T, planarKilledLaw d.T P R s ≤
        (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ))) →
      ∀ (t : Icc (0:ℝ) d.T) (c : ℝ),
      (∫w, (Real.sqrt (C.timeGaussianCoefficient ε f w+c)-
        Real.sqrt (clip (K:ℝ) (C.timeGaussianCoefficient ε f w)+c))^2
        ∂planarKilledOccupation d.T hT.le P R t) < δ := by
  obtain ⟨K, hK⟩ := ((C.occupation_clip_error_tendsto f hf hi).eventually
    (Iio_mem_nhds hδ)).exists
  refine ⟨K, ?_⟩
  intro ε hε P R hd t c
  exact ((C.timeGaussianKilledOccupation_diffusion_residual ε hε P R hd t
    f hf hi (K:ℝ) (Nat.cast_nonneg K) c).2).trans_lt hK

/-- The occupation bound is the expected energy along the actual stopped
paths, with integrability proved before evaluating the real integrals. -/
theorem timeGaussianKilledPath_diffusion_residual_energy
    (ε : ℝ) (hε : 0<ε)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (hd : ∀s:Icc (0:ℝ) d.T, planarKilledLaw d.T P R s ≤
      (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ)))
    (t : Icc (0:ℝ) d.T) (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (K : ℝ) (hK : 0≤K) (c : ℝ) :
    let F := C.timeGaussianCoefficient ε f
    let E := fun w => (Real.sqrt (F w+c)-Real.sqrt (clip K (F w)+c))^2
    Integrable (fun u => planarPathCoefficientIntegral E d.T hT.le
      (min t (planarPathExit d.T hT.le R u)) u) (P:Measure _) ∧
    (∫u, planarPathCoefficientIntegral E d.T hT.le
      (min t (planarPathExit d.T hT.le R u)) u ∂(P:Measure _)) ≤
      ∫w, |f w-clip K (f w)|
        ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  let F := C.timeGaussianCoefficient ε f
  let E := fun w => (Real.sqrt (F w+c)-Real.sqrt (clip K (F w)+c))^2
  have hm : Measurable F := C.timeGaussianCoefficient_measurable ε f hf
  have hE : Measurable E :=
    ((hm.add_const c).sqrt.sub
      ((((continuous_clip K).measurable.comp hm).add_const c).sqrt)).pow_const 2
  obtain ⟨hei, hb⟩ := C.timeGaussianKilledOccupation_diffusion_residual
    ε hε P R hd t f hf hi K hK c
  obtain ⟨hpi, heq⟩ := planarKilledOccupation_integrable_primitive
    d.T hT.le P R t E hE hei
  exact ⟨hpi, heq.symm.trans_le hb⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
