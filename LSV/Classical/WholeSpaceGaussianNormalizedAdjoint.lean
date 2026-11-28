import LSV.Classical.WholeSpaceGaussianCutoffTransport
import LSV.Classical.WholeSpaceGaussianNormalizedBounds
import LSV.PlanarAdjointGaussianMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The true near-field density is the normalized adjoint integral of
the same actual cutoff source. No density representation is added as a
premise; it follows from the constructed source measure and Euler kernel. -/
theorem localizedGaussianEulerNearDensity_eq_normalized_profile
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0 < ε)
    (n j k : ℕ) (y : ℝ × ℝ) :
    C.localizedGaussianEulerNearDensity H ε n j k y =
      ∫z, ((C.localizedGaussianField H ε (4*n+3)).eulerStep
        ((k:ℝ)*planarEulerMesh d.T j) (planarEulerMesh d.T j)).adjointParabolicProfile
          (C.timeGaussianCutoffDensity ε n ((k:ℝ)*planarEulerMesh d.T j))
          (Real.sqrt (planarEulerMesh d.T j)) y z := by
  rw [C.localizedGaussianEulerNearDensity_eq_source_integral H ε hε n j k y]
  exact PlanarGaussianStep.integral_density_eq_adjointParabolicProfile _ _ _
    (Real.sqrt_pos.mpr (planarEulerMesh_pos d.T hT j)) y

/-- The source in the strong Taylor formula is precisely the real
Gaussian profile for the cell-averaged coefficients. The source coordinate
is y−√h z, while the mean parameter is √h times the actual drift average. -/
theorem localizedGaussianEulerNearDensity_eq_normalized_source
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0 < ε)
    (n j k : ℕ) (y : ℝ × ℝ) :
    let F := C.localizedGaussianField H ε (4*n+3)
    let t := (k:ℝ)*planarEulerMesh d.T j
    let h := planarEulerMesh d.T j
    let L := fun i x => planarCholesky (F.eulerAveragedCovariance t h 0 x)
      (F.eulerAveragedCovariance t h 1 x) (F.eulerAveragedCovariance t h 2 x) i
    C.localizedGaussianEulerNearDensity H ε n j k y =
      ∫z, planarAdjointGaussianSource (C.timeGaussianCutoffDensity ε n t)
        (fun x => Real.sqrt h * F.eulerAveragedDrift t h 0 x)
        (fun x => Real.sqrt h * F.eulerAveragedDrift t h 1 x)
        (L 0) (L 1) (L 2) (y-Real.sqrt h • z) z := by
  rw [C.localizedGaussianEulerNearDensity_eq_normalized_profile H ε hε n j k y]
  rw [(C.localizedGaussianField H ε (4*n+3)).eulerStep_adjointProfile_eq_cell_averages
    _ _ (planarEulerMesh_pos d.T hT j)]
  rfl

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
