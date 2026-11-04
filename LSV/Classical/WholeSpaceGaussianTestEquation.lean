import LSV.Classical.WholeSpaceACTestEquation
import LSV.SpatialGaussianTestHeat

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Gaussian time-dependent tests in the weak equation of the actual
whole-space LSV law. The additional Laplacian follows from differentiation
under the integral and integration by parts; no time-dependent weak
identity or heat equation is an input. -/
theorem law_equation_gaussian_test (H : WholeSpaceGeneratorFluxes C)
    (R : ℝ) (hR : R∈Icc 0 d.T) (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫z,spatialGaussianTest (ε*(1+R)) φ z ∂(C.law R : Measure (ℝ×ℝ)))=
      (∫z,spatialGaussianTest ε φ z ∂(μ₀ : Measure (ℝ×ℝ)))+
      (∫s in 0..R,∫z,ε/2*(
        spatialGaussianTest (ε*(1+s)) (partialX (partialX φ)) z+
        spatialGaussianTest (ε*(1+s)) (partialY (partialY φ)) z)
          ∂(C.law s : Measure (ℝ×ℝ)))+
      ∫s in 0..R,∫z,∑i : Fin 4,
        spatialGeneratorJet (spatialGaussianTest (ε*(1+s)) φ) i z*
          d.wholeSpaceGeneratorFluxVector C.density i (s,z) := by
  have hh:=C.law_equation_AC_within H R hR (spatialGaussianACTest R ε hε φ hφ hc)
  change (∫z,spatialGaussianTimeTest ε φ (R,z) ∂(C.law R : Measure (ℝ×ℝ)))=
    (∫z,spatialGaussianTimeTest ε φ (0,z) ∂(μ₀ : Measure (ℝ×ℝ)))+
    (∫s in 0..R,∫z,spatialGaussianTimeRate ε φ (s,z) ∂(C.law s : Measure (ℝ×ℝ)))+
    ∫s in 0..R,∫z,∑i : Fin 4,
      spatialGeneratorJet (fun y=>spatialGaussianTimeTest ε φ (s,y)) i z*
        d.wholeSpaceGeneratorFluxVector C.density i (s,z) at hh
  simp only [spatialGaussianTimeTest,add_zero,mul_one] at hh
  rw [hh]
  congr 2
  rw [intervalIntegral.integral_of_le hR.1,intervalIntegral.integral_of_le hR.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>spatialGaussianTimeRate_heat ε hε φ hφ hc s hs.1.le z)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
