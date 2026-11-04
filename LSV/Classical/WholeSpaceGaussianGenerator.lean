import LSV.Classical.WholeSpaceGaussianFluxEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Linear generator built from the positive smoothed density, the
averaged original drift and the covariance with its derived heat term. -/
def timeGaussianGenerator (ε : ℝ) (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  C.timeGaussianCovariance ε 0 w*partialX (partialX φ) w.2/2+
  C.timeGaussianCovariance ε 1 w*partialY (partialX φ) w.2+
  C.timeGaussianCovariance ε 2 w*partialY (partialY φ) w.2/2+
  C.timeGaussianDrift ε 0 w*partialX φ w.2+
  C.timeGaussianDrift ε 1 w*partialY φ w.2

theorem timeGaussianFluxVector_eq_density (ε : ℝ) (hε : 0<ε)
    (i : Fin 4) (w : ℝ×(ℝ×ℝ)) (ht : 0≤w.1) :
    C.timeGaussianFluxVector ε i w=
      C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) w*C.timeGaussianDensity ε w := by
  rw [mul_comm]
  exact (C.timeGaussianCoefficient_flux ε hε (C.generatorCoefficientVector i) w ht).symm

/-- The regularised covariance adds εI, but the price drift remains the
average of -av/(2M). Adding -ε/2 to that drift would violate this identity. -/
theorem timeGaussianGenerator_flux_identity (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) (ht : 0≤w.1) :
    C.timeGaussianDensity ε w*C.timeGaussianGenerator ε φ w=
      (ε/2*(partialX (partialX φ) w.2+partialY (partialY φ) w.2))*C.timeGaussianDensity ε w+
      ∑i : Fin 4,spatialGeneratorJet φ i w.2*C.timeGaussianFluxVector ε i w := by
  simp_rw [C.timeGaussianFluxVector_eq_density ε hε _ w ht]
  simp only [Fin.sum_univ_succ,Fin.isValue,Fin.sum_univ_zero,add_zero,
    spatialGeneratorJet,generatorCoefficientVector,Matrix.cons_val_zero,Matrix.cons_val_succ]
  change C.timeGaussianDensity ε w*
    ((C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) w+ε)*
        partialX (partialX φ) w.2/2+
      C.timeGaussianCoefficient ε (d.wholeSpaceMixedCovariance C.density) w*partialY (partialX φ) w.2+
      (C.timeGaussianCoefficient ε (fun u=>d.eta (u.1,u.2.2)^2) w+ε)*partialY (partialY φ) w.2/2+
      (-C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) w/2)*partialX φ w.2+
      C.timeGaussianCoefficient ε (fun u=>d.b (u.1,u.2.2)) w*partialY φ w.2)=_
  ring

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
