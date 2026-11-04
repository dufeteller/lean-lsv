import LSV.FiniteGridSpatialControl
import LSV.Classical.FiniteGridFisherEnergy

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- The constructed family carries all finite equations, entropy and H4
bounds, Fisher bounds, actual W1,1-gradient bounds, and spatial translations
TOGETHER. This is the spatial part of the forthcoming compactness argument;
time translations and subsequence extraction remain to prove. -/
theorem finite_fourier_trajectories_spatial_control (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ G B : ℝ, 0 ≤ G ∧ 0 ≤ B ∧ ∀ N (hN : 0 < N) m κ, 0 < κ →
      ∃ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
        (∀ k, (s.D k).conditionalEntropy ≤ g.initial.conditionalEntropy+g.T*G) ∧
        (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
          (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i)))+
        (∑ i : Fin N, g.tau N*(1-g.rhoStar)*(s.D i.succ).dissipation/8) ≤
          g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G ∧
        (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B ∧
        (∑ i : Fin N, g.tau N*(s.D i.succ).gradientL1^2) ≤ 2*B ∧
        ∀ h : ℝ × ℝ,
          (∑ i : Fin N, g.tau N*(s.D i.succ).spatialTranslationL1 h)^2 ≤
            2*g.T*B*(|h.1|+|h.2|)^2 := by
  obtain ⟨G,B,hG,hB,hexists⟩ := g.finite_fourier_trajectories_with_fisher hg
  refine ⟨G,B,hG,hB,?_⟩
  intro N hN m κ hκ
  obtain ⟨s,hu,he,hf⟩ := hexists N hN m κ hκ
  refine ⟨s,hu,he,hf,s.gradient_sum_bound (g.tau_positive N hN).le B hf,?_⟩
  exact fun h => s.spatial_translation_sum_squared (g.tau_positive N hN).le g.T
    (g.total_grid_time N hN) B hf h
end ClassicalPeriodicScalarCurve
end
end LSV
