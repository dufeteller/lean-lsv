import LSV.Classical.OriginalWholeSpaceRegularFokkerPlanck
import LSV.Classical.WholeSpaceGaussianLocalizedWeakSolution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The same original-data construction supplies the regular nonlinear
Fokker--Planck curve and actual localized weak SDEs for every Gaussian
regularization. The Brownian drivers, stochastic integrals and martingale identities
for every smooth compact spatial test are constructed on those same laws. Their positive-time marginals are not yet identified
with the unlocalized regularized Fokker--Planck curve. -/
theorem original_localized_weak_solutions
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃H : WholeSpaceFokkerPlanck C,
      WholeSpaceRootRegularity d.T C.density ∧
      ∀ε : ℝ,0<ε→∀m : ℕ,∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
        P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
        d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H.fluxes ε m) P ∧
        ∀φ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
          MeasureTheory.Martingale ((C.localizedGaussianField H.fluxes ε m).pathGeneratorCompensated φ d.T hT.le)
            (planarNaturalPathFiltration d.T) (P:Measure _) := by
  obtain ⟨C,H,hreg⟩:=d.original_whole_space_regular_fokker_planck
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec hc
  refine ⟨C,H,hreg,?_⟩
  intro ε hε m
  obtain ⟨P,hinit,hsde,hweak⟩:=
    C.localizedGaussianEuler_exists_weak_solution H.fluxes hlam hi₀ ε hε m
  exact ⟨P,hinit,hsde,fun φ hφ hcφ=>(hweak φ hφ hcφ).1⟩

end OriginalLSVCoefficientValues
end
end LSV
