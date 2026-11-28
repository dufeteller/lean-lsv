import LSV.Classical.WholeSpaceGaussianNormalizedAdjoint
import LSV.Classical.WholeSpaceGaussianAveragedC3

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Five actual parameters of the normalized Euler Gaussian: the two
means and the three entries of the Cholesky factor of the cell-averaged
covariance. The localization is exactly the one used by the near field. -/
def normalizedEulerGaussianParameter (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n : ℕ) (t h : ℝ) : Fin 5 → (ℝ × ℝ) → ℝ :=
  let F := C.localizedGaussianField H ε (4*n+3)
  let L := fun i x => planarCholesky (F.eulerAveragedCovariance t h 0 x)
    (F.eulerAveragedCovariance t h 1 x) (F.eulerAveragedCovariance t h 2 x) i
  ![fun x => Real.sqrt h*F.eulerAveragedDrift t h 0 x,
    fun x => Real.sqrt h*F.eulerAveragedDrift t h 1 x,L 0,L 1,L 2]

/-- The source uses the actual density frozen at the same cell start t.
It is not a source with independently chosen coefficients or density. -/
def normalizedEulerGaussianSource (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n : ℕ) (t h : ℝ) (x z : ℝ × ℝ) : ℝ :=
  let P := C.normalizedEulerGaussianParameter H ε n t h
  planarAdjointGaussianSource (C.timeGaussianCutoffDensity ε n t)
    (P 0) (P 1) (P 2) (P 3) (P 4) x z

/-- Exact normalization of the true Euler near-field density, including
the displacement in its source coordinate. -/
theorem localizedGaussianEulerNearDensity_eq_profile_source
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0 < ε)
    (n j k : ℕ) (y : ℝ × ℝ) :
    C.localizedGaussianEulerNearDensity H ε n j k y =
      ∫z, C.normalizedEulerGaussianSource H ε n
        ((k : ℝ)*planarEulerMesh d.T j) (planarEulerMesh d.T j)
        (y-Real.sqrt (planarEulerMesh d.T j) • z) z :=
  C.localizedGaussianEulerNearDensity_eq_normalized_source H ε hε n j k y

/-- Strictly positive normalized pivots are inherited from the actual
cell covariance, for every cell and every source position. -/
theorem normalizedEulerGaussianParameter_pivots
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) (t h : ℝ) (hh : 0 < h) (x : ℝ × ℝ) :
    Real.sqrt ε ≤ C.normalizedEulerGaussianParameter H ε n t h 2 x ∧
      Real.sqrt ε ≤ C.normalizedEulerGaussianParameter H ε n t h 4 x := by
  obtain ⟨K,hK,hb⟩ := C.localizedGaussianEuler_normalized_parameters_uniform H hlampos hi₀ ε hε (4*n+3)
  have hs := (hb t h hh x).2.2
  exact ⟨hs.1,hs.2.2.2.1⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
