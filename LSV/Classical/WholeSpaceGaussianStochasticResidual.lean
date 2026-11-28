import LSV.Classical.WholeSpaceGaussianDiffusionResidual
import LSV.PlanarStoppedEnergyOccupation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Actual stochastic residuals of the averaged and clipped diffusion
coefficients are bounded by the single original occupation budget. The
only stochastic inputs are the genuine certificates of the two pieces. -/
theorem timeGaussian_stochastic_residual_energy
    (ε : ℝ) (hε : 0<ε)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (hd : ∀s:Icc (0:ℝ) d.T, planarKilledLaw d.T P R s ≤
      (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ)))
    (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (K : ℝ) (hK : 0≤K) (c : ℝ) :
    let F := C.timeGaussianCoefficient ε f
    let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)
    ∀ (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ×ℝ) → ℝ)
      (A B : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ)),
      d.LocalizedBracketIntegralPiece hT.le (P:Measure _) ℱ W
        (fun s u=>Real.sqrt (F (s,u (scalarTimeClamp d.T hT.le s))+c))
        (fun _ _=>1) (planarPathExit d.T hT.le R) A →
      d.LocalizedBracketIntegralPiece hT.le (P:Measure _) ℱ W
        (fun s u=>Real.sqrt (clip K (F (s,u (scalarTimeClamp d.T hT.le s)))+c))
        (fun _ _=>1) (planarPathExit d.T hT.le R) B →
      Integrable (fun u=>‖A u-B u‖^2) (P:Measure _) ∧
      (∫u, ‖A u-B u‖^2 ∂(P:Measure _)) ≤
        4*(∫w, |f w-clip K (f w)|
          ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous)) := by
  dsimp only
  intro W A B hA hB
  have hm := C.timeGaussianCoefficient_measurable ε f hf
  obtain ⟨hocc,hbudget⟩ := C.timeGaussianKilledOccupation_diffusion_residual
    ε hε P R hd ⟨d.T,hT.le,le_rfl⟩ f hf hi K hK c
  obtain ⟨hint,hmax⟩ := d.planar_integral_pieces_residual_occupation hT P R W
    (fun w=>Real.sqrt (C.timeGaussianCoefficient ε f w+c))
    (fun w=>Real.sqrt (clip K (C.timeGaussianCoefficient ε f w)+c))
    (hm.add_const c).sqrt ((((continuous_clip K).measurable.comp hm).add_const c).sqrt)
    A B hA hB hocc
  exact ⟨hint,hmax.trans (mul_le_mul_of_nonneg_left hbudget (by norm_num))⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
