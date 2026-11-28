import LSV.Classical.WholeSpaceGaussianKilledCoefficientEquality
import LSV.Classical.WholeSpaceGaussianLocalizedGenerator
import LSV.Classical.WholeSpaceGaussianFokkerPlanck

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Coefficient equality before exit identifies the entire generator on
the killed occupation, regardless of where the test is supported. -/
theorem localizedGaussian_generator_eq_ae_killed
    (H:WholeSpaceGeneratorFluxes C) (ε:ℝ) (n:ℕ)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (t:Icc (0:ℝ) d.T) (φ:ℝ×ℝ→ℝ) :
    (C.localizedGaussianField H ε (4*n+3)).generator φ =ᵐ[
      planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t] C.timeGaussianGenerator ε φ := by
  filter_upwards [planarKilledOccupation_time_mem d.T hT.le P (2*((n:ℝ)+1)) t,
    planarKilledOccupation_spatial_lt d.T hT.le P (2*((n:ℝ)+1)) t] with w ht hz
  have hs:w.1∈Icc 0 d.T := ⟨ht.1.le,ht.2.trans t.2.2⟩
  have hball:w.2∈Metric.closedBall (0:ℝ×ℝ) (((4*n+3:ℕ):ℝ)+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨hc,hb⟩ := C.localizedGaussianField_eq_on_closedBall ε (4*n+3) w.1 hs w.2 hball
  rw [PlanarCoefficientField.generator_formula]
  change C.localizedGaussianDrift ε (4*n+3) 0 w*partialX φ w.2+
    C.localizedGaussianDrift ε (4*n+3) 1 w*partialY φ w.2+
    C.localizedGaussianCovariance ε (4*n+3) 0 w*partialX (partialX φ) w.2/2+
    C.localizedGaussianCovariance ε (4*n+3) 1 w*partialY (partialX φ) w.2+
    C.localizedGaussianCovariance ε (4*n+3) 2 w*partialY (partialY φ) w.2/2=_
  simp only [hb,hc,timeGaussianGenerator]
  ring

/-- Integrability of the actual stopped generators comes from the
original flux budgets and domination, not a uniform bound on localized
coefficients or on the initial price. -/
theorem localizedGaussian_generator_integrable_killed
    (H:WholeSpaceGeneratorFluxes C) (ε:ℝ) (hε:0<ε) (n:ℕ)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hd:∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P (2*((n:ℝ)+1)) s≤
      (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ)))
    (t:Icc (0:ℝ) d.T) (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
    Integrable ((C.localizedGaussianField H ε (4*n+3)).generator φ)
      (planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t) := by
  have hG := C.timeGaussianCoefficient_integrable_occupation ε hε (C.timeGaussianGenerator ε φ)
    ((C.timeGaussianGenerator_density_integrable H ε hε φ hφ hc).congr
      (ae_of_all _ (fun w=>mul_comm (C.timeGaussianDensity ε w) (C.timeGaussianGenerator ε φ w))))
  exact (hG.mono_measure (C.timeGaussianKilledOccupation_le ε P (2*((n:ℝ)+1)) hd t)).congr
    (C.localizedGaussian_generator_eq_ae_killed H ε n P t φ).symm

theorem localizedGaussian_generator_error_integral_eq
    (H:WholeSpaceGeneratorFluxes C) (ε:ℝ) (n:ℕ)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (t:Icc (0:ℝ) d.T) (φ:ℝ×ℝ→ℝ) (g:ℝ×(ℝ×ℝ)→ℝ) :
    (∫w,|(C.localizedGaussianField H ε (4*n+3)).generator φ w-g w|
      ∂planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t)=
    ∫w,|C.timeGaussianGenerator ε φ w-g w|
      ∂planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t :=
  integral_congr_ae ((C.localizedGaussian_generator_eq_ae_killed H ε n P t φ).mono
    (fun w hw=>congrArg (fun a:ℝ=>|a-g w|) hw))

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
