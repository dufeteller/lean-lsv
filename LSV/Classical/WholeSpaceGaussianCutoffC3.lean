import LSV.Classical.WholeSpaceGaussianCutoffSource
import LSV.Classical.WholeSpaceGaussianSpatialC3

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

theorem timeGaussianDensity_contDiff_three (ε : ℝ) (hε : 0<ε)
    (r : ℝ) (hr : 0≤r) : ContDiff ℝ 3 (fun z=>C.timeGaussianDensity ε (r,z)) :=
  spatialGaussianLawDensity_contDiff_three (C.law r) (ε*(1+r))
    (mul_pos hε (by linarith))

/-- The actual cutoff density satisfies the spatial smoothness needed
by the strong Euler Taylor argument, including at the initial time. -/
theorem timeGaussianCutoffDensity_contDiff_three (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (r : ℝ) (hr : 0≤r) : ContDiff ℝ 3 (C.timeGaussianCutoffDensity ε n r) :=
  ((spatialAdjointBufferCutoff_smooth n).of_le (by simp)).mul
    (C.timeGaussianDensity_contDiff_three ε hε r hr)

/-- Every genuine Fréchet derivative through order three is integrable.
This statement does not yet assert a bound uniform in the frozen time. -/
theorem timeGaussianCutoffDensity_iteratedFDeriv_integrable (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (r : ℝ) (hr : 0≤r) (m : ℕ) (hm : m≤3) :
    Integrable (iteratedFDeriv ℝ m (C.timeGaussianCutoffDensity ε n r)) volume :=
  ((C.timeGaussianCutoffDensity_contDiff_three ε hε n r hr).continuous_iteratedFDeriv
    (by exact_mod_cast hm)).integrable_of_hasCompactSupport
      ((C.timeGaussianCutoffDensity_compact ε n r).iteratedFDeriv m)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
