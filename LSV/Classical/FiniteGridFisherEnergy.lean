import LSV.FiniteGridFisherEnergy
import LSV.Classical.UniformGridFisher

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- A coherent family of actual finite trajectories with all previous
energy bounds AND the density Fisher estimate. There is no supplied
trajectory or joint positive-time law among the inputs. -/
theorem finite_fourier_trajectories_with_fisher (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ G B : ℝ, 0 ≤ G ∧ 0 ≤ B ∧ ∀ N (hN : 0 < N) m κ, 0 < κ →
      ∃ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
        (∀ k, (s.D k).conditionalEntropy ≤ g.initial.conditionalEntropy+g.T*G) ∧
        (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
          (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i)))+
        (∑ i : Fin N, g.tau N*(1-g.rhoStar)*(s.D i.succ).dissipation/8) ≤
          g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G ∧
        (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B := by
  obtain ⟨G,hG,hexists⟩ := g.finite_fourier_grid_uniform_energy hg
  obtain ⟨K,C,hK,hC,hFisher⟩ := g.solved_grid_fisher_uniform hg
  let R := g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G
  let B := K*(8*|R|/(1-g.rhoStar))+g.T*C
  have hgap : 0 < 1-g.rhoStar := sub_pos.mpr g.rhoStar_lt_one
  have hT := g.positive_T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨G,B,hG,hB,?_⟩
  intro N hN m κ hκ
  obtain ⟨D,c,hD0,hprofile,hmass,hsteps,hres,hu,he⟩ := hexists N hN m κ hκ
  let s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ :=
    ⟨D,c,hD0,hprofile,hmass,hsteps,fun i => (hres i).1,fun i => (hres i).2⟩
  refine ⟨s,hu,he,?_⟩
  have hd := dissipation_sum_of_penalized_energy (g.tau N) κ (1-g.rhoStar) R
    (g.tau_positive N hN).le hκ.le hgap
    (fun i : Fin N => h4Energy g.initial.Lx g.initial.Ly
      (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (c i)))
    (fun i : Fin N => (D i.succ).dissipation)
    (fun _ => h4Energy_nonnegative _ _ _) he
  exact fisher_sum_of_dissipation (g.tau N) g.T K C (8*|R|/(1-g.rhoStar))
    (g.tau_positive N hN).le hK (g.total_grid_time N hN)
    (fun i : Fin N => (D i.succ).priceFisher+(D i.succ).factorFisher)
    (fun i : Fin N => (D i.succ).dissipation)
    (hFisher N hN m κ D hsteps) hd
end ClassicalPeriodicScalarCurve
end
end LSV
