import LSV.Classical.WholeSpaceGaussianLocalization
import LSV.Classical.WholeSpaceGaussianProbabilityCurve
import LSV.PlanarEulerIncrementMGF

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Euler law made from the actual localized coefficients and the initial
law of the same Gaussian-regularised curve. -/
def localizedGaussianEulerLaw (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m : ℕ) (h : ℝ) : ProbabilityMeasure (ℕ→ℝ×ℝ) :=
  (C.localizedGaussianField H ε m).eulerTrajectoryLaw h (C.timeGaussianLaw ε 0)

theorem localizedGaussianEulerLaw_initial (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m : ℕ) (h : ℝ) :
    (C.localizedGaussianEulerLaw H ε m h).map (fun z=>z 0)=
      spatialGaussianSmoothedLaw μ₀ ε := by
  change ((C.localizedGaussianField H ε m).eulerTrajectoryLaw h
    (C.timeGaussianLaw ε 0)).map (fun z=>z 0)=_
  rw [PlanarCoefficientField.eulerTrajectoryLaw_initial,C.timeGaussianLaw_initial]

/-- Uniform weighted-increment estimates for the concrete approximations.
The constant is produced from the original G0 bounds, before choosing the
mesh, weights, projection, exponential parameter or terminal index. -/
theorem localizedGaussianEulerLaw_weighted_mgf (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃K : ℝ,0≤K ∧ ∀h,0<h→∀v : ℝ×ℝ,v=(1,0) ∨ v=(0,1)→
      ∀w : ℕ→ℝ,∀r : ℝ,∀n : ℕ,
      (∫⁻z,ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w n z))
        ∂(C.localizedGaussianEulerLaw H ε m h : Measure (ℕ→ℝ×ℝ)))≤
        ENNReal.ofReal (Real.exp (∑k∈Finset.range n,h*K*(|r*w k|+(r*w k)^2/2))) := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  refine ⟨K,hK,?_⟩
  intro h hh v hv w r n
  apply (C.localizedGaussianField H ε m).eulerTrajectoryLaw_weighted_coordinate_mgf
    ε K h hε hh
  · exact hb.mono (fun t ht i=> (ht.1 i).1)
  · exact hb.mono (fun t ht i=> (ht.2 i).1)
  · exact C.localizedGaussianCovariance_elliptic H ε hε m
  · exact hv

/-- The three covariance entries of every actual Euler step are its
time-cell integrals, for every cell and every starting position. -/
theorem localizedGaussianEulerStep_factorization (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) (t h : ℝ) (hh : 0<h) (z : ℝ×ℝ) :
    let F:=C.localizedGaussianField H ε m
    ((F.eulerStep t h).lowerXX z)^2=planarCellIntegral (F.covariance 0) t h z ∧
    (F.eulerStep t h).lowerXX z*(F.eulerStep t h).lowerYX z=
      planarCellIntegral (F.covariance 1) t h z ∧
    ((F.eulerStep t h).lowerYX z)^2+((F.eulerStep t h).lowerYY z)^2=
      planarCellIntegral (F.covariance 2) t h z := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  apply (C.localizedGaussianField H ε m).eulerStep_factorization t h ε hh hε z
  · intro i
    exact planarCellIntegral_slice_integrable _
      ((C.localizedGaussianField H ε m).covariance_measurable i) t h K
      ((hb.mono (fun t ht=>(ht.2 i).1)).filter_mono ae_restrict_le) z
  · exact ((C.localizedGaussianCovariance_elliptic H ε hε m).mono
      (fun t ht=>ht z)).filter_mono ae_restrict_le

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
