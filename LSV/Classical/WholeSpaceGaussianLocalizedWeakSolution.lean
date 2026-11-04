import LSV.Classical.WholeSpaceGaussianLocalizedSDE
import LSV.PlanarEulerGeneratorMartingaleLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- For every localized regularization, the same constructed path law
carries the Brownian SDE and the full smooth-compact-test martingale problem.
Its actual marginals solve the forward equation for those localized fields.
No comparison with the unlocalized curve is silently included. -/
theorem localizedGaussianEuler_exists_weak_solution
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε m) P ∧
      ∀φ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.localizedGaussianField H ε m).pathGeneratorCompensated φ d.T hT.le)
          (planarNaturalPathFiltration d.T) (P:Measure _) ∧
        ∀t : Icc (0:ℝ) d.T,
          (∫z,φ z ∂(planarPathMarginal d.T hT.le P t:Measure (ℝ×ℝ)))=
            (∫z,φ z ∂(planarPathMarginal d.T hT.le P 0:Measure (ℝ×ℝ)))+
            ∫s in Ioc (0:ℝ) t.1,∫z,(C.localizedGaussianField H ε m).generator φ (s,z)
              ∂(planarPathMarginal d.T hT.le P s:Measure (ℝ×ℝ)) := by
  obtain ⟨P,σ,hσ,hlim,hinit,hmart,hsde⟩:=C.localizedGaussianEuler_exists_path_sde H hlampos hi₀ ε hε m
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  have hbd:=hb.mono (fun t ht i=>(ht.1 i).1)
  have hLd:=hb.mono (fun t ht i=>(ht.1 i).2)
  have hbc:=hb.mono (fun t ht i=>(ht.2 i).1)
  have hLc:=hb.mono (fun t ht i=>(ht.2 i).2)
  refine ⟨P,hinit,hsde,?_⟩
  intro φ hφ hcφ
  have hM:=(C.localizedGaussianField H ε m).euler_limit_generator_martingales
    ε K d.T hε hK hT L hbd hLd hbc hLc
    (C.localizedGaussianCovariance_elliptic H ε hε m) (C.timeGaussianLaw ε 0) σ hσ P hlim φ hφ hcφ
  refine ⟨hM,?_⟩
  obtain ⟨A,hA⟩:=hφ.continuous.bounded_above_of_compact_support hcφ
  obtain ⟨B,hB,L',hg⟩:=(C.localizedGaussianField H ε m).generator_compact_test_bounds_lipschitz
    K hK L hbd hLd hbc hLc φ hφ hcφ
  exact (C.localizedGaussianField H ε m).pathMarginal_generator_equation φ hφ A hA B
    (hg.mono (fun t ht=>ht.1)) d.T hT.le P hM

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
