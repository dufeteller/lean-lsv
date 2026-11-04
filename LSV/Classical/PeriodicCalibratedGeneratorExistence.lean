import LSV.PeriodicCalibratedGeneratorExistence
import LSV.Classical.TorusLawWeakEquation

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Auxiliary FIXED-SMOOTH-TORUS existence with the genuine calibrated law
and full physical-coordinate generator. All joint objects and their common
subsequence are constructed; the only supplied law curve is the independent
scalar target. This is not the original whole-space stochastic theorem. -/
theorem exists_periodic_calibrated_law_generator (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) :
    ∃ S : ClassicalSelectedFiniteDensitySequence g, ∃ L : S.StrongDensityLimit,
      Continuous (S.torusLawReal hg L) ∧
      S.torusLawReal hg L 0=g.initialTorusLaw ∧
      (∀ t : ℝ, ∀ ht : t ∈ Icc 0 g.T,
        ProbabilityMeasure.map (S.torusLawReal hg L t) (fun z : UnitAddTorus (Fin 2) => z 0)=g.scalarTorusLaw ⟨t,ht⟩) ∧
      Integrable (S.torusEffectiveVariance L) (S.lawOccupation hg L) ∧
      Integrable (S.torusMixedCovariance L) (S.lawOccupation hg L) ∧
      Integrable S.torusFactorDiffusion (S.lawOccupation hg L) ∧
      Integrable S.torusFactorDrift (S.lawOccupation hg L) ∧
      (∀ w : ℝ × UnitAddTorus (Fin 2), w.1 ∈ Icc 0 g.T → ∀ u v : ℝ,
        0 ≤ S.torusEffectiveVariance L w*u^2+2*S.torusMixedCovariance L w*u*v+S.torusFactorDiffusion w*v^2) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
      ∀ β β' : ℝ → ℝ, ∀ K : NNReal, LipschitzWith K β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β g.T=0 →
      ∃ f : C(UnitAddTorus (Fin 2),ℝ),
        (∀ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=φ z) ∧
        (∫ t, ∫ z, β' t*f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)+
        (∫ t, ∫ z, β t*S.torusGenerator L φ (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)+
        β 0*(∫ z, f z ∂(g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=0 := by
  obtain ⟨S⟩ := g.selected_density_sequence_exists hg
  obtain ⟨L⟩ := S.strong_density_limit_exists hg
  refine ⟨S,L,S.torusLawReal_continuous hg L,S.torusLawReal_initial_eq hg L,
    (fun t ht => S.torusLawReal_price_marginal hg L t ht),S.torusEffectiveVariance_law_integrable hg L,
    S.torusMixedCovariance_law_integrable hg L,S.torusFactorDiffusion_law_integrable hg L,
    S.torusFactorDrift_law_integrable hg L,S.torus_covariance_quadratic_nonnegative L,?_⟩
  intro φ hφ hp β β' K hβ hβ' hd hT
  exact S.actual_torus_iterated_law_weak_equation hg L φ hφ hp β β' K hβ hβ' hd hT
end ClassicalPeriodicScalarCurve
end
end LSV
