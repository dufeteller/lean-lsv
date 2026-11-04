import LSV.ActualDensityFiniteRankApproximation
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def diagonalPenalty (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem diagonalPenalty_positive (n : ℕ) : 0 < diagonalPenalty n := by
  unfold diagonalPenalty
  positivity

theorem diagonalPenalty_le_one (n : ℕ) : diagonalPenalty n ≤ 1 := by
  unfold diagonalPenalty
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem diagonalPenalty_tendsto : Tendsto diagonalPenalty atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- An actual selected sequence of solved finite systems, not a sequence
of densities with convergence or a limiting equation included as a field. -/
structure SelectedFiniteDensitySequence (g : SmoothPeriodicScalarCurve) where
  B : ℝ
  R : ℝ
  nonnegative_B : 0 ≤ B
  nonnegative_R : 0 ≤ R
  trajectory : ∀ n : ℕ,
    (g.toScalarGrid (n+1) (Nat.succ_pos n)).FiniteFourierTrajectory n (diagonalPenalty n)
  penalty_budget : ∀ n, (∑ i : Fin (n+1), g.tau (n+1)*diagonalPenalty n*
    h4Energy g.initial.Lx g.initial.Ly
      (finiteEntropyPotential ((g.toScalarGrid (n+1) (Nat.succ_pos n)).basisFunctions n)
        ((trajectory n).c i))) ≤ R
  fisher_budget : ∀ n, (∑ i : Fin (n+1), g.tau (n+1)*
    (((trajectory n).D i.succ).priceFisher+((trajectory n).D i.succ).factorFisher)) ≤ B

/-- Selection is justified by the previously constructed finite systems and
simultaneous estimates, at N=n+1, m=n and kappa=1/(n+1). -/
theorem SmoothPeriodicScalarCurve.selected_density_sequence_exists
    (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    Nonempty (SelectedFiniteDensitySequence g) := by
  classical
  obtain ⟨B,R,hB,hR,hExists⟩ := g.actual_density_two_budget_family hg
  have h (n : ℕ) := hExists (n+1) (Nat.succ_pos n) n (diagonalPenalty n) (diagonalPenalty_positive n)
  choose s hs hf using h
  exact ⟨⟨B,R,hB,hR,s,hs,hf⟩⟩

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def density (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ := (S.trajectory n).gridDensity w.1 w.2

theorem density_integrable (n : ℕ) : Integrable (S.density n)
    (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
  (S.trajectory n).gridDensity_space_time_integrable

theorem density_L1 (n : ℕ) :
    (∫ w, |S.density n w| ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=g.T := by
  have hh := (S.trajectory n).gridDensity_space_time_L1
  change (∫ w, |S.density n w| ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=
    ((n+1:ℕ):ℝ)*g.tau (n+1) at hh
  rw [g.total_grid_time (n+1) (Nat.succ_pos n)] at hh
  exact hh

theorem time_mesh_tendsto : Tendsto (fun n : ℕ => g.tau (n+1)) atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := g.T)).mul diagonalPenalty_tendsto
  convert hh using 1
  · funext n
    simp only [SmoothPeriodicScalarCurve.tau,diagonalPenalty,Nat.cast_add,Nat.cast_one]
    ring
  · simp

/-- One common selected sequence has the strong L1 temporal modulus; no
new extraction, limiting density, or compactness assumption is used. -/
theorem density_time_modulus (hg : g.SmoothFactorTimeProfile) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      Integrable (fun w : ℝ × (ℝ × ℝ) => S.density n (w.1+h,w.2)-S.density n w)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ), |S.density n (w.1+h,w.2)-S.density n w|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε := by
  obtain ⟨δ,hδ,hm⟩ := g.actual_density_strong_time_modulus hg S.R S.B S.nonnegative_B ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm] with n hn
  exact hn (n+1) (Nat.succ_pos n) (diagonalPenalty n) (diagonalPenalty_positive n).le
    (diagonalPenalty_le_one n) (S.trajectory n) (S.penalty_budget n) (S.fisher_budget n)

/-- The same sequence is uniformly approximated by one actual spatial
finite-rank operator at each tolerance. -/
theorem density_finite_rank_approximation (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ n : ℕ,
      Integrable (fun w : ℝ × (ℝ × ℝ) => S.density n w-
        finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
          (fourierFilterTests g.initial.Lx g.initial.Ly)
          (fourierFilterOutputs g.initial.Lx g.initial.Ly a) ((S.trajectory n).gridDensity w.1) w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ), |S.density n w-
        finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
          (fourierFilterTests g.initial.Lx g.initial.Ly)
          (fourierFilterOutputs g.initial.Lx g.initial.Ly a) ((S.trajectory n).gridDensity w.1) w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε := by
  obtain ⟨a,ha⟩ := g.actual_density_uniform_finite_rank S.B S.nonnegative_B ε hε
  exact ⟨a,fun n => ha (n+1) (Nat.succ_pos n) n (diagonalPenalty n) (S.trajectory n) (S.fisher_budget n)⟩
end SelectedFiniteDensitySequence
end
end LSV
