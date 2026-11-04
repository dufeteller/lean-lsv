import LSV.Classical.WholeSpaceGaussianMartingaleLimit
import LSV.PlanarPathOriginalSDE

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- A genuine weak SDE for each localized Gaussian regularization, on the
same continuous path law constructed from Euler. The five martingales and
all coefficient budgets are proved upstream from C; none is an input here.
This result does not identify positive-time marginals with the uncut curve. -/
theorem localizedGaussianEuler_exists_path_sde
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>C.localizedGaussianEulerContinuousLaw H ε m (σ n))
        atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      (C.localizedGaussianField H ε m).PathCovarianceMartingales d.T hT.le P ∧
      d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε m) P := by
  letI : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
  obtain ⟨K₀,hK₀,P,σ,hσ,hlim,hinit,hmart,hm⟩:=
    C.localizedGaussianEuler_exists_martingale_limit H hlampos hi₀ ε hε m
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  refine ⟨P,σ,hσ,hlim,hinit,hmart,?_⟩
  exact d.planar_path_martingales_original_sde hT (C.localizedGaussianField H ε m)
    ε K L hε hK (hb.mono (fun t ht i=>(ht.1 i).1))
    (hb.mono (fun t ht i=>(ht.2 i).1)) (hb.mono (fun t ht i=>(ht.2 i).2))
    (C.localizedGaussianCovariance_elliptic H ε hε m) P
    hmart.1 hmart.2.1 hmart.2.2.1 hmart.2.2.2

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
