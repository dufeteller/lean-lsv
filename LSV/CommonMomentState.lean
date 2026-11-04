import LSV.ContinuousMomentPointwiseModulus

open MeasureTheory Set
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The endpoint selected by the jump interpolation depends ONLY on time,
not on the endpoint values or the test function. -/
theorem finiteJumpPath_common_endpoint {N : ℕ} (times : Fin N → ℝ)
    (hmono : Monotone times) (t : ℝ) :
    ∃ k : Fin (N+1), ∀ E : Fin (N+1) → ℝ,
      finiteJumpPath (E 0) times (fun i => E i.succ-E i.castSucc) t=E k := by
  classical
  let I := Finset.univ.filter (fun i => times i < t)
  by_cases hI : I.Nonempty
  · let k := I.max' hI
    have hk : times k < t := (Finset.mem_filter.mp (I.max'_mem hI)).2
    have hiff (i : Fin N) : times i < t ↔ i ≤ k := by
      constructor
      · intro hi
        exact I.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      · intro hi
        exact (hmono hi).trans_lt hk
    refine ⟨k.succ,?_⟩
    intro E
    have hs : (∑ i : Fin N, (E i.succ-E i.castSucc)*rightHeaviside (times i) t)=
        ∑ i ∈ Finset.Iic k, (E i.succ-E i.castSucc) := by
      conv_rhs => rw [← Finset.sum_ite_mem_eq]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ≤ k
      · simp [rightHeaviside,(hiff i).mpr hi,hi]
      · have ht : ¬times i < t := by simpa only [hiff i] using hi
        simp [rightHeaviside,ht,hi]
    dsimp [finiteJumpPath]
    rw [hs,Fin.sum_Iic_sub k E]
    ring
  · refine ⟨0,?_⟩
    intro E
    have hn (i : Fin N) : ¬times i < t := by
      intro hi
      exact hI ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    simp [finiteJumpPath,rightHeaviside,hn]

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem grid_times_monotone : Monotone (fun i : Fin N => (i.val:ℝ)*g.tau) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.positive_tau.le

def momentStateIndex (s : g.FiniteFourierTrajectory m κ) (t : ℝ) : Fin (N+1) :=
  Classical.choose (finiteJumpPath_common_endpoint (fun i : Fin N => (i.val:ℝ)*g.tau) (grid_times_monotone (g := g)) t)

def momentStateDensity (s : g.FiniteFourierTrajectory m κ) (t : ℝ) : ℝ × ℝ → ℝ :=
  (s.D (s.momentStateIndex t)).p

/-- All test moments at a fixed time are moments of ONE common actual
probability density, rather than endpoint choices depending on each test. -/
theorem momentStateDensity_pairing (s : g.FiniteFourierTrajectory m κ) (t : ℝ)
    (φ : ℝ × ℝ → ℝ) :
    densityTestPairing g.initial.Lx g.initial.Ly (s.momentStateDensity t) φ=s.momentInterpolant φ t := by
  exact (Classical.choose_spec (finiteJumpPath_common_endpoint
    (fun i : Fin N => (i.val:ℝ)*g.tau) (grid_times_monotone (g := g)) t)
    (fun k => densityTestPairing g.initial.Lx g.initial.Ly (s.D k).p φ)).symm

theorem momentStateDensity_positive (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) :
    0 < s.momentStateDensity t z := (s.D (s.momentStateIndex t)).pp z

theorem momentStateDensity_smooth (s : g.FiniteFourierTrajectory m κ) (t : ℝ) :
    ContDiff ℝ ∞ (s.momentStateDensity t) := (s.D (s.momentStateIndex t)).sp

theorem momentStateDensity_mass (s : g.FiniteFourierTrajectory m κ) (t : ℝ) :
    rectIntegral g.initial.Lx g.initial.Ly (fun x y => s.momentStateDensity t (x,y))=1 :=
  s.mass (s.momentStateIndex t)
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
