import LSV.Classical.WholeSpaceGaussianKilledComparison
import LSV.Classical.WholeSpaceGaussianSpatialResidual
import LSV.Classical.WholeSpaceGaussianKilledExhaustion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- A single family of actual localized diffusions carries the initial
law, the Brownian SDE, comparison, mass exhaustion and the correct marginal
limits. The only missing analytic input is named explicitly: convergence
of the complete positive Euler defect sums for each localization. It is
not a conclusion of this assembly and is not an additional book hypothesis.
No compatibility or coupling of the different path probabilities is assumed. -/
theorem localizedGaussianEuler_family_with_test_martingales_of_defects
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε)
    (hdef : ∀n : ℕ,Tendsto
      (C.localizedGaussianEulerDestinationDefectSum H ε (4*n+3) (2*((n:ℝ)+1)))
      atTop (𝓝 0)) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) d.T,planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) d.T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal d.T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) ∧
      (∀n,∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.localizedGaussianField H ε (4*n+3)).pathGeneratorCompensated φ d.T hT.le)
          (planarNaturalPathFiltration d.T) (P n:Measure _)) := by
  classical
  have hex := fun n=>C.localizedGaussianEuler_exists_exit_dynkin_subsequence H hlampos hi₀ ε hε n
  choose P σ hσ hlim hinit hsde hdy using hex
  have hd (n : ℕ) (t : Icc (0:ℝ) d.T) :
      planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ)) :=
    C.localizedGaussianEuler_killed_comparison_of_defects H ε (4*n+3)
      (2*((n:ℝ)+1)) (σ n) (hσ n) (P n) (hlim n)
      ((hdef n).comp (hσ n).tendsto_atTop) t
  refine ⟨P,hinit,hsde,hd,?_,?_,?_⟩
  · exact planarPath_terminal_exit_probability_tendsto d.T hT.le P
      (fun n=>2*((n:ℝ)+1))
      (C.timeGaussianKilled_exhaustion H ε hε P hd hdy ⟨d.T,hT.le,le_rfl⟩).1
  · intro t
    exact C.timeGaussianLocalizedMarginals_converge_of_comparison H ε hε P hd hdy t
  · intro n φ hφ hcφ
    obtain ⟨K,hK,L,hb⟩ := C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε (4*n+3)
    exact (C.localizedGaussianField H ε (4*n+3)).euler_limit_generator_martingales
      ε K d.T hε hK hT L (hb.mono (fun t ht i=>(ht.1 i).1))
      (hb.mono (fun t ht i=>(ht.1 i).2)) (hb.mono (fun t ht i=>(ht.2 i).1))
      (hb.mono (fun t ht i=>(ht.2 i).2)) (C.localizedGaussianCovariance_elliptic H ε hε (4*n+3))
      (C.timeGaussianLaw ε 0) (σ n) (hσ n) (P n) (hlim n) φ hφ hcφ

/-- Retain the original interface for callers that need only the laws and
their comparison; the richer construction above carries test martingales too. -/
theorem localizedGaussianEuler_family_of_defects
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε)
    (hdef : ∀n : ℕ,Tendsto
      (C.localizedGaussianEulerDestinationDefectSum H ε (4*n+3) (2*((n:ℝ)+1))) atTop (𝓝 0)) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) d.T,planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) d.T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal d.T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) := by
  obtain ⟨P,hi,hs,hd,he,hm,_⟩ :=
    C.localizedGaussianEuler_family_with_test_martingales_of_defects H hlampos hi₀ ε hε hdef
  exact ⟨P,hi,hs,hd,he,hm⟩

/-- The same constructed family, with all compact-test martingales retained. -/
theorem localizedGaussianEuler_family_with_test_martingales
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) d.T,planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) d.T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal d.T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) ∧
      (∀n,∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.localizedGaussianField H ε (4*n+3)).pathGeneratorCompensated φ d.T hT.le)
          (planarNaturalPathFiltration d.T) (P n:Measure _)) :=
  C.localizedGaussianEuler_family_with_test_martingales_of_defects H hlampos hi₀ ε hε
    (fun n=>C.localizedGaussianEuler_defects_tendsto_of_near_error H hlampos hi₀ ε hε n
      (C.localizedGaussianEuler_near_error_tendsto H hlampos hi₀ ε hε n))

/-- Localized diffusion laws with the comparison and exhaustion proved
from the actual Euler kernels. -/
theorem localizedGaussianEuler_family
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) :
    ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀n,(P n).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε) ∧
      (∀n,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) (P n)) ∧
      (∀n,∀t:Icc (0:ℝ) d.T,planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t≤
        (C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))) ∧
      Tendsto (fun n=>(P n:Measure _).real
        {f | ¬PlanarPathAlive (2*((n:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}) atTop (𝓝 0) ∧
      (∀t:Icc (0:ℝ) d.T,∀f:ℝ×ℝ→ℝ,Measurable f→
        (∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
        Tendsto (fun n=>∫z,f z ∂(planarPathMarginal d.T hT.le (P n) t.1:Measure (ℝ×ℝ)))
          atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ))))) :=
  C.localizedGaussianEuler_family_of_defects H hlampos hi₀ ε hε
    (fun n => C.localizedGaussianEuler_defects_tendsto_of_near_error H hlampos hi₀ ε hε n
      (C.localizedGaussianEuler_near_error_tendsto H hlampos hi₀ ε hε n))

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
