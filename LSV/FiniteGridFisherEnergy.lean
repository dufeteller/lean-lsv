import LSV.UniformGridFisher

open MeasureTheory Set
open scoped ContDiff BigOperators
namespace LSV
noncomputable section
namespace PeriodicScalarGrid
variable {N : ℕ}

/-- A finite trajectory with its actual coefficient vectors and residual
identities. This is constructed below; it is never postulated as a solution
of the limiting PDE. -/
structure FiniteFourierTrajectory (g : PeriodicScalarGrid N) (m : ℕ) (κ : ℝ) where
  D : Fin (N+1) → TorusLSVData
  c : Fin N → g.Coefficients m
  initial_eq : D 0=g.initial
  profile : ∀ k, (D k).Lx=g.initial.Lx ∧ (D k).Ly=g.initial.Ly ∧ (D k).q=g.q k
  mass : ∀ k, rectIntegral g.initial.Lx g.initial.Ly (fun x y => (D k).p (x,y))=1
  steps : ∀ i : Fin N, g.Step m κ i (D i.castSucc) (D i.succ)
  candidate_eq : ∀ i, D i.succ=g.candidate m i (c i)
  residual_eq : ∀ i, (g.coeff i).penalizedFiniteResidual (g.q i.succ) (D i.castSucc).p
    g.tau κ (g.basisFunctions m) (c i)=0
end PeriodicScalarGrid

/-- Actual dissipation sum is bounded by the proved penalized energy sum.
No pointwise-in-time dissipation bound is needed or assumed. -/
theorem dissipation_sum_of_penalized_energy {N : ℕ}
    (τ κ gap R : ℝ) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (hgap : 0 < gap)
    (P D : Fin N → ℝ) (hP : ∀ i, 0 ≤ P i)
    (he : (∑ i, τ*κ*P i)+(∑ i, τ*gap*D i/8) ≤ R) :
    (∑ i, τ*D i) ≤ 8*|R|/gap := by
  have hp : 0 ≤ ∑ i, τ*κ*P i := Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg hτ hκ) (hP i))
  have hw : (∑ i, τ*gap*D i/8)=(gap/8)*(∑ i, τ*D i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hw] at he
  apply (le_div_iff₀ hgap).mpr
  nlinarith [le_abs_self R]

/-- The density Fisher sum follows from the same finite trajectory's
energy bound, with no separate derivative estimate assumed for that
trajectory. All fixed-torus constants are independent of N,m,kappa. -/
theorem fisher_sum_of_dissipation {N : ℕ} (τ T K C B : ℝ)
    (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hTime : (N:ℝ)*τ=T)
    (F D : Fin N → ℝ) (hF : ∀ i, F i ≤ K*D i+C)
    (hD : (∑ i, τ*D i) ≤ B) :
    (∑ i, τ*F i) ≤ K*B+T*C := by
  calc
    _ ≤ ∑ i, (K*(τ*D i)+τ*C) := Finset.sum_le_sum (fun i _ => by
      convert mul_le_mul_of_nonneg_left (hF i) hτ using 1 <;> ring)
    _ = K*(∑ i, τ*D i)+((N:ℝ)*τ)*C := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ K*B+T*C := by rw [hTime]; exact add_le_add (mul_le_mul_of_nonneg_left hD hK) le_rfl

namespace SmoothPeriodicScalarCurve

/-- A coherent family of actual finite trajectories with all previous
energy bounds AND the density Fisher estimate. There is no supplied
trajectory or joint positive-time law among the inputs. -/
theorem finite_fourier_trajectories_with_fisher (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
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
end SmoothPeriodicScalarCurve
end
end LSV
