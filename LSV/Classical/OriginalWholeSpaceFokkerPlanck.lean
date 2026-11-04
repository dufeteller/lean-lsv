import LSV.Classical.OriginalWholeSpaceWeakEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- One global Fokker--Planck solution with all four actual identified
fluxes. Its continuous law curve, occupation density and initial trace
are the fields of `C`. No stochastic reconstruction is built into this
analytic proposition. -/
structure WholeSpaceFokkerPlanck
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀) : Prop where
  fluxes : WholeSpaceGeneratorFluxes C
  equation : ∀ φ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
    ∀ β β' : ℝ→ℝ,∀ K : NNReal,LipschitzWith K β→Continuous β'→
      (∀ t,HasDerivAt β (β' t) t)→β d.T=0→
      Integrable (fun w=>β' w.1*φ w.2*C.density w)
        ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      Integrable (d.wholeSpaceWeakGeneratorKernel C.density β φ)
        ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∫ w,β' w.1*φ w.2*C.density w ∂(compactTimeMeasure d.T).prod volume)+
        (∫ w,d.wholeSpaceWeakGeneratorKernel C.density β φ w ∂(compactTimeMeasure d.T).prod volume)+
        β 0*(∫ z,φ z ∂(μ₀ : Measure (ℝ×ℝ)))=0

theorem WholeSpaceDensityCurve.fokkerPlanck
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C) : WholeSpaceFokkerPlanck C :=
  ⟨H,fun φ hφ hc β β' K hβ hβ' hd ht=>C.weak_equation H φ hφ hc β β' K hβ hβ' hd ht⟩

/-- Actual whole-space nonlinear Fokker--Planck existence from the
original real-factor coefficient assumptions and Gaussian factor initial
moment. The approximation family, common density and continuous law curve,
all nonlinear fluxes and the PDE are constructed rather than assumed.
There is no initial price moment, rho-x derivative or b-y derivative. -/
theorem original_whole_space_fokker_planck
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
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,WholeSpaceFokkerPlanck C := by
  obtain ⟨C,H⟩:=d.original_whole_space_generator_fluxes hT lam hlam μ₀ hi₀
    h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,C.fokkerPlanck H⟩

end OriginalLSVCoefficientValues
end
end LSV
