import LSV.Classical.WholeSpaceGaussianGlobalPathLimit
import LSV.Classical.WholeSpaceOriginalGeneratorMartingales
import LSV.PlanarCompactTestLocalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous-path law with the constructed density and all prescribed
Fokker--Planck marginals, directly from the original analytic hypotheses.
No path law, tightness, subsequence or convergence is supplied in input.
The original martingale problem is deliberately not included here. -/
theorem original_whole_space_global_path_law
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐz∂volume.restrict {z:ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐt∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐt∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      Nonempty (WholeSpaceGeneratorFluxes C) ∧
      ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
        (∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1) ∧
        P.map (fun u=>u ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
        (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
          (planarPathMarginal_continuous d.T hT.le P)=
            ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (C.density w)) := by
  obtain ⟨C,H⟩ := d.original_whole_space_generator_fluxes hT lam hlam μ₀ hi₀
    h K hK D DD hDm hDDm hb hsec hc
  obtain ⟨P,hm,hi,ho⟩ := C.exists_global_path_law H hlam hi₀
  exact ⟨C,⟨H⟩,P,hm,hi,ho⟩

/-- Original analytic data produce a single continuous path law with the
prescribed density, initial law and every compact smooth generator martingale.
The covariance compensators and Brownian reconstruction are separate steps. -/
theorem original_whole_space_compact_test_martingale_problem
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐz∂volume.restrict {z:ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐt∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐt∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃H : WholeSpaceGeneratorFluxes C,
      ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
        (∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1) ∧
        P.map (fun u=>u ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
        (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
          (planarPathMarginal_continuous d.T hT.le P)=
            ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (C.density w)) ∧
        (∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
          Martingale ((C.originalPathField H).pathGeneratorCompensated φ d.T hT.le)
            (planarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) ∧
        (letI : Fact ((0:ℝ)≤d.T) := ⟨hT.le⟩
          ∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→
            ProbabilityTheory.Locally (fun X=>Martingale X
              (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
                (planarNaturalPathFiltration d.T)) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
              (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
                (planarNaturalPathFiltration d.T))
              ((C.originalPathField H).pathGeneratorCompensated φ d.T hT.le)
                (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) := by
  obtain ⟨C,H⟩ := d.original_whole_space_generator_fluxes hT lam hlam μ₀ hi₀
    h K hK D DD hDm hDDm hb hsec hc
  obtain ⟨P,hm,hM⟩ := C.exists_global_path_law_original_generator_martingales H hlam hi₀
  have hi : P.map (fun u=>u ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ := by
    have hh := hm ⟨0,le_rfl,hT.le⟩
    rw [planarPathMarginal_of_mem,C.initial] at hh
    exact hh
  have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=ᵐ[compactTimeMeasure d.T]
        narrowContinuousKernel C.law C.continuous := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hm ⟨t,ht⟩)
  refine ⟨C,H,P,hm,hi,?_,hM,?_⟩
  · rw [Measure.compProd_congr hk]
    exact C.occupation
  · intro φ hφ
    apply d.planar_smooth_generator_local_martingale_of_compact_tests hT
      (C.originalPathField H) P _ hM φ hφ
    intro ψ hψ hcψ
    rw [Measure.compProd_congr hk]
    exact C.originalPathField_generator_integrable H ψ hψ hcψ

end OriginalLSVCoefficientValues
end
end LSV
