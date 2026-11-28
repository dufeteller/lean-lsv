import LSV.Classical.WholeSpaceOriginalCovarianceMartingales

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- One path law carrying the original Fokker--Planck density and both
coordinate local martingales with their actual covariance compensators.
This interface records conclusions of the construction, not extra hypotheses. -/
structure OriginalCovariancePathLaw (H:WholeSpaceGeneratorFluxes C) where
  pathLaw:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)
  marginals:∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le pathLaw t.1=C.law t.1
  initial:pathLaw.map (fun u=>u ⟨0,le_rfl,hT.le⟩)=μ₀
  occupation:(compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le pathLaw)
    (planarPathMarginal_continuous d.T hT.le pathLaw)=
      ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (C.density w))
  generator_martingales:∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
    Martingale ((C.originalPathField H).pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
  coordinate:Fin 2→Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ
  coordinate_adapted:∀i,StronglyAdapted
    (relativeCompletedFiltration (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
      (coordinate i)
  coordinate_continuous:∀i u,Continuous (coordinate i · u)
  coordinate_initial:∀i u,coordinate i ⟨0,le_rfl,hT.le⟩ u=0
  coordinate_original:∀ᵐu∂(pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)),∀i t,
    coordinate i t u=(C.originalPathField H).pathCompensated d.T hT.le i t u
  coordinate_local:
    letI : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
    ∀i,ProbabilityTheory.Locally (fun X=>Martingale X
      (relativeCompletedFiltration (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
      (relativeCompletedFiltration (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (coordinate i) (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
  covariance_local:
    letI : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
    ∀i j,ProbabilityTheory.Locally (fun X=>Martingale X
      (relativeCompletedFiltration (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
      (relativeCompletedFiltration (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (fun t u=>coordinate i t u*coordinate j t u-(C.originalPathField H).pathCovariance d.T hT.le
          (PlanarCoefficientField.coordinateCovarianceIndex i j) t u)
        (pathLaw:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))

theorem exists_original_covariance_path_law (H:WholeSpaceGeneratorFluxes C) (hlampos:0<lam)
    (hi₀:Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    Nonempty (C.OriginalCovariancePathLaw H) := by
  letI : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
  obtain ⟨P,hm,hcompact,V,hVa,hVc,hV0,hVe,hVl,hQl,_⟩:=C.exists_global_path_law_original_covariance_martingales H hlampos hi₀
  have hinit:P.map (fun u=>u ⟨0,le_rfl,hT.le⟩)=μ₀ := by
    have hh:=hm ⟨0,le_rfl,hT.le⟩
    rw [planarPathMarginal_of_mem,C.initial] at hh
    exact hh
  have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=ᵐ[compactTimeMeasure d.T]
        narrowContinuousKernel C.law C.continuous := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hm ⟨t,ht⟩)
  have hocc:(compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=
        ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (C.density w)) := by
    rw [Measure.compProd_congr hk]
    exact C.occupation
  exact ⟨{
    pathLaw := P
    marginals := hm
    initial := hinit
    occupation := hocc
    generator_martingales := hcompact
    coordinate := V
    coordinate_adapted := hVa
    coordinate_continuous := hVc
    coordinate_initial := hV0
    coordinate_original := hVe
    coordinate_local := hVl
    covariance_local := hQl
  }⟩

end WholeSpaceDensityCurve

/-- Original analytic hypotheses produce the global martingale problem
and the three covariance compensators, with the original trace and density.
No density curve, path law, martingale or compensator is supplied as input. -/
theorem original_whole_space_covariance_martingale_problem
    (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    (lam:ℝ) (hlam:0<lam) (μ₀:ProbabilityMeasure (ℝ×ℝ))
    (hi₀:Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (h:d.ClassicalSourceDerivatives)
    (K:ℝ) (hK:0≤K) (D DD:ℝ×ℝ→ℝ)
    (hDm:Measurable D) (hDDm:Measurable DD)
    (hb:∀ᵐz∂volume.restrict {z:ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec:∀ᵐt∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc:∀ᵐt∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃C:d.WholeSpaceDensityCurve hT lam hlam.le μ₀,∃H:WholeSpaceGeneratorFluxes C,
      Nonempty (C.OriginalCovariancePathLaw H) := by
  obtain ⟨C,H⟩:=d.original_whole_space_generator_fluxes hT lam hlam μ₀ hi₀
    h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,H,C.exists_original_covariance_path_law H hlam hi₀⟩

end OriginalLSVCoefficientValues
end
end LSV
