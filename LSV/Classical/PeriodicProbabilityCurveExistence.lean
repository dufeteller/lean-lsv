import LSV.PeriodicProbabilityCurveExistence
import LSV.Classical.AllTimeTorusMarginal

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Smooth FIXED-TORUS auxiliary existence, now with a constructed narrowly
continuous probability curve, exact initial probability law, the SAME
occupation density and actual nonlinear weak equation. No joint limiting
law, flux or compactness subsequence is supplied in the input. -/
theorem exists_periodic_probability_curve (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) :
    ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
    ∃ μ : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2)),
      Continuous μ ∧ μ 0=g.initialTorusLaw ∧
      (∀ t : ℝ, ∀ ht : t ∈ Icc 0 g.T,
        ProbabilityMeasure.map (μ t) (fun z : UnitAddTorus (Fin 2) => z 0)=g.scalarTorusLaw ⟨t,ht⟩) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
        w.1 ∉ Ioc 0 g.T → p w=0) ∧
      (∫ w, p w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=g.T ∧
      ((fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y))) =ᵐ[
        activePriceMeasure g.T g.initial.Lx] g.q) ∧
      (∀ f : C(UnitAddTorus (Fin 2),ℝ),
        (fun t => ∫ z, f z ∂(μ t : Measure (UnitAddTorus (Fin 2)))) =ᵐ[compactTimeMeasure g.T]
          (fun t => ∫ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)*p (t,z)
            ∂rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
      ∀ β β' : ℝ → ℝ, ∀ K : NNReal, LipschitzWith K β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β g.T=0 →
      (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φ (w.1.2,w.2)*g.limitAssociatedDensity p w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      (∫ w, g.limitGeneratorKernel p β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ=0 := by
  obtain ⟨S⟩ := g.selected_density_sequence_exists hg
  obtain ⟨L⟩ := S.strong_density_limit_exists hg
  refine ⟨L.density,S.torusLawReal hg L,S.torusLawReal_continuous hg L,
    S.torusLawReal_initial_eq hg L,(fun t ht => S.torusLawReal_price_marginal hg L t ht),L.nonnegative,L.support,L.mass,?_,?_,?_⟩
  · exact S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  · exact S.torusLawReal_occupation_moments hg L
  · intro φ hφ hp β β' K hβ hβ' hd hT
    exact S.actual_weak_identity_smooth_periodic hg L φ hφ hp β β' K hβ hβ' hd hT
end ClassicalPeriodicScalarCurve
end
end LSV
