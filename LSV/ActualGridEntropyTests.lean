import LSV.SelectedFiniteDensitySequence
import LSV.TemporalCellQuadrature
import LSV.GlobalEnergyBV

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

def gridEntropy (s : g.FiniteFourierTrajectory m κ) : ℝ → ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).conditionalEntropy)

def gridDissipation (s : g.FiniteFourierTrajectory m κ) : ℝ → ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).dissipation)

def gridEntropySource (s : g.FiniteFourierTrajectory m κ) : ℝ → ℝ :=
  finiteCellStep g.tau (fun i =>
    (2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+(s.D i.succ).sourceHx/2)/(1-g.rhoStar))

/-- Entropy and dissipation here are those of the ACTUAL solved Fourier
trajectory. Its one-step entropy estimate is derived from the finite equations. -/
theorem actual_grid_entropy_increment (s : g.FiniteFourierTrajectory m κ)
    (hκ : 0≤κ) (i : Fin N) :
    (s.D i.succ).conditionalEntropy-(s.D i.castSucc).conditionalEntropy+
      g.tau*((1-g.rhoStar)/8)*(s.D i.succ).dissipation ≤
      g.tau*((2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+
        (s.D i.succ).sourceHx/2)/(1-g.rhoStar)) := by
  obtain ⟨z,hz,hres,he⟩ := s.steps i
  have hp := h4Energy_nonnegative g.initial.Lx g.initial.Ly (finiteEntropyPotential (g.basisFunctions m) z)
  have hp' := mul_nonneg (mul_nonneg g.positive_tau.le hκ) hp
  have hh : (s.D i.succ).conditionalEntropy-(s.D i.castSucc).conditionalEntropy+
      g.tau*(1-g.rhoStar)*(s.D i.succ).dissipation/8 ≤
      g.tau*(2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+
        (s.D i.succ).sourceHx/2)/(1-g.rhoStar) := by linarith
  convert hh using 1 <;> ring

/-- Exact weak entropy estimate with left-endpoint test quadrature. The
boundary contributions are DERIVED by discrete integration by parts. -/
theorem actual_grid_entropy_test (s : g.FiniteFourierTrajectory m κ)
    (hκ : 0≤κ) (β β' : ℝ → ℝ) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hβ : ∀ t, 0≤β t) :
    -(∫ t, β' t*s.gridEntropy t)+
      ∑ i : Fin N, β ((i.val:ℝ)*g.tau)*
        (g.tau*((1-g.rhoStar)/8)*(s.D i.succ).dissipation) ≤
      (∑ i : Fin N, β ((i.val:ℝ)*g.tau)*g.tau*
        ((2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+
          (s.D i.succ).sourceHx/2)/(1-g.rhoStar)))+
      β 0*(s.D 0).conditionalEntropy-
      β ((N:ℝ)*g.tau)*(s.D (Fin.last N)).conditionalEntropy := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (s.actual_grid_entropy_increment hκ i) (hβ ((i.val:ℝ)*g.tau)))
  have he := (finiteCellStep_time_integration_by_parts g.tau g.positive_tau.le
    (fun i => (s.D i).conditionalEntropy) β β' hβ' hd).2
  change (∫ t, β' t*s.gridEntropy t)=_ at he
  simp_rw [mul_add] at hh
  rw [Finset.sum_add_distrib] at hh
  have hsrc : (∑ i : Fin N, β ((i.val:ℝ)*g.tau)*
      (g.tau*((2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+
      (s.D i.succ).sourceHx/2)/(1-g.rhoStar))))=
      ∑ i : Fin N, β ((i.val:ℝ)*g.tau)*g.tau*
      ((2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+
      (s.D i.succ).sourceHx/2)/(1-g.rhoStar)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hsrc] at hh
  linarith

/-- Interior smooth tests kill both endpoint terms, without imposing an
initial entropy bound uniform across approximations. -/
theorem actual_grid_entropy_compact_test (s : g.FiniteFourierTrajectory m κ)
    (hκ : 0≤κ) (φ : scalarCompactTests)
    (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 ((N:ℝ)*g.tau)) (hp : ∀ t, 0≤φ t) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*s.gridEntropy t)+
      (∑ i : Fin N, φ ((i.val:ℝ)*g.tau)*
        (g.tau*((1-g.rhoStar)/8)*(s.D i.succ).dissipation)) ≤
      ∑ i : Fin N, φ ((i.val:ℝ)*g.tau)*g.tau*
        ((2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+
          (s.D i.succ).sourceHx/2)/(1-g.rhoStar)) := by
  have h0 : φ 0=0 := Function.notMem_support.mp (fun h => (lt_irrefl (0:ℝ)) (hs (subset_closure h)).1)
  have hT : φ ((N:ℝ)*g.tau)=0 :=
    Function.notMem_support.mp (fun h => (lt_irrefl _) (hs (subset_closure h)).2)
  have hh := s.actual_grid_entropy_test hκ φ (deriv (φ : ℝ → ℝ))
    (φ.property.1.continuous_deriv (by simp : (1:ℕ∞)≤∞))
    (fun t => (φ.property.1.differentiable (by simp) t).hasDerivAt) hp
  simpa only [h0,hT,zero_mul,add_zero,sub_zero] using hh
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
