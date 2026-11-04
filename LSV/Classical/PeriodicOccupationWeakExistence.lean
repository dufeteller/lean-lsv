import LSV.PeriodicOccupationWeakExistence
import LSV.Classical.ActualWeakSmoothPeriodicLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Existence of a genuine periodic occupation density satisfying the
nonlinear weak equation. The only positive-time solution supplied in the input
is the INDEPENDENT smooth scalar curve g; no joint weak density or compactness
subsequence is an input. The joint density is constructed from solved finite
systems. A narrowly continuous joint law and the original whole-space theorem
remain separate obligations. -/
theorem exists_periodic_occupation_weak_density (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) :
    ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
        w.1 ∉ Ioc 0 g.T → p w=0) ∧
      (∫ w, p w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=g.T ∧
      ((fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y))) =ᵐ[
        activePriceMeasure g.T g.initial.Lx] g.q) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
      ∀ β β' : ℝ → ℝ, ∀ K : NNReal, LipschitzWith K β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β g.T=0 →
      (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φ (w.1.2,w.2)*g.limitAssociatedDensity p w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      (∫ w, g.limitGeneratorKernel p β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ=0 := by
  obtain ⟨S⟩ := g.selected_density_sequence_exists hg
  obtain ⟨L⟩ := S.strong_density_limit_exists hg
  refine ⟨L.density,L.nonnegative,L.support,L.mass,?_,?_⟩
  · exact S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  · intro φ hφ hp β β' K hβ hβ' hd hT
    exact S.actual_weak_identity_smooth_periodic hg L φ hφ hp β β' K hβ hβ' hd hT
end ClassicalPeriodicScalarCurve
end
end LSV
