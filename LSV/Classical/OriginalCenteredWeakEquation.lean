import LSV.Classical.OriginalCenteredGeneratorFluxes
import LSV.SmoothCompactTestBounds

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Every compact smooth test satisfies the actual approximation equation
on the common physical plane for all sufficiently large tori. The finite
exceptional prefix is derived solely from the support of the test. -/
theorem periodicEntropyFamily_centered_weak_equation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (β β' : ℝ→ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hd : ∀ t,HasDerivAt β (β' t) t) (hterm : β d.T=0) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    ∀ᶠ n : ℕ in atTop,
      let S:=F.systems n
      let L:=F.limit n
      let hg:=d.classicalScalarCurve_profile hT n lam hlam μ₀
      Integrable (fun w=>β' w.1*φ w.2*d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w)
        ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      Integrable (S.centeredActualGeneratorKernel L β φ)
        ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∫ w,β' w.1*φ w.2*d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w
        ∂(compactTimeMeasure d.T).prod volume)+
      (∫ w,S.centeredActualGeneratorKernel L β φ w ∂(compactTimeMeasure d.T).prod volume)+
      β 0*(∫ z,φ z ∂(S.centeredLaw hg L 0 : Measure (ℝ×ℝ)))=0 := by
  intro F
  obtain ⟨R,M,_,_,hzx,hzy,_⟩:=smooth_compact_test_generator_bounds φ hφ hc
  obtain ⟨N,hN⟩:=exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N:ℝ)≤n := by exact_mod_cast hn
  have hn' : R<driftTorusRadius n := by
    unfold driftTorusRadius
    have h0:=Nat.cast_nonneg (α:=ℝ) n
    linarith
  have hx : R<(d.classicalScalarCurve hT n lam hlam μ₀).initial.Lx/2 := by
    change R<(2*driftTorusRadius n)/2
    linarith
  exact (F.systems n).centered_actual_weak_equation
    (d.classicalScalarCurve_profile hT n lam hlam μ₀) (F.limit n) R hx hx
    φ hφ hzx hzy β β' K hβ hβ' hd hterm

end OriginalLSVCoefficientValues
end
end LSV
