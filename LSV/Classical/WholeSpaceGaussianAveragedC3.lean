import LSV.PlanarCellC3
import LSV.Classical.WholeSpaceGaussianLocalizedC3Budgets
import LSV.SpatialC3IteratedBounds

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

/-- The actual drift and covariance cell averages of the localized
Gaussian Euler scheme are C3 for every time cell of positive length.
One constant bounds all six jets and their genuine first derivatives,
uniformly in the cell start, length and spatial position. Only the
original Gaussian factor moment is used. -/
theorem localizedGaussianEuler_averaged_uniform_C3 (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃K : ℝ, 0 ≤ K ∧ ∀t h : ℝ, 0 < h →
      (∀i : Fin 2, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt
          (spatialTestJet ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) j) z K) ∧
      (∀i : Fin 3, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt
          (spatialTestJet ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) j) z K) := by
  obtain ⟨K,hK,hk⟩ := C.localizedGaussianField_uniform_global_C3_budget H hlampos hi₀ ε hε m
  exact ⟨K,hK,(C.localizedGaussianField H ε m).eulerAveragedCoefficients_uniform_C3 K hk⟩

/-- Operator norms, rather than only coordinate derivatives: the same
actual averages have a uniform bound on iterated derivatives of every
order through three. These bounds do not deteriorate as the mesh tends
to zero. The constants may depend on epsilon and the localization. -/
theorem localizedGaussianEuler_averaged_iteratedFDeriv_uniform (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃B : ℝ, 0 ≤ B ∧ ∀t h : ℝ, 0 < h →
      (∀i : Fin 2, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) ∧
        ∀n : ℕ, n ≤ 3 → ∀z,
          ‖iteratedFDeriv ℝ n ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) z‖ ≤ B) ∧
      (∀i : Fin 3, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) ∧
        ∀n : ℕ, n ≤ 3 → ∀z,
          ‖iteratedFDeriv ℝ n ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) z‖ ≤ B) := by
  obtain ⟨K,hK,hk⟩ := C.localizedGaussianEuler_averaged_uniform_C3 H hlampos hi₀ ε hε m
  refine ⟨4*K,by positivity,?_⟩
  intro t h hh
  constructor
  · intro i
    have H := (hk t h hh).1 i
    exact ⟨H.1,fun n hn z => spatial_iteratedFDeriv_le_of_jet_C1 _ H.1 z K
      (fun j => H.2 j z) n hn⟩
  · intro i
    have H := (hk t h hh).2 i
    exact ⟨H.1,fun n hn z => spatial_iteratedFDeriv_le_of_jet_C1 _ H.1 z K
      (fun j => H.2 j z) n hn⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
