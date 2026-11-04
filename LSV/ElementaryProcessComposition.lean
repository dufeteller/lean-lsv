import LSV.ElementaryIntegralComposition

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Stopping the grid has the same effect as stopping the resulting integral. -/
theorem elementaryMartingaleProcess_stopped_grid {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ)
    (t u : ι) (ω : Ω) :
    elementaryMartingaleProcess M τ H N (min t u) ω=
      elementaryMartingaleProcess M (fun k => min t (τ k)) H N u ω := by
  apply Finset.sum_congr rfl
  intro k hk
  simp only [elementaryMartingaleSegment,min_assoc,min_left_comm]

/-- The cell increment formula remains exact on cells partially traversed
by the observation time. -/
theorem elementaryMartingaleProcess_partial_cell {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (N k : ℕ) (hk : k<N) (t : ι) (ω : Ω) :
    elementaryMartingaleProcess M τ H N (min t (τ (k+1))) ω-
      elementaryMartingaleProcess M τ H N (min t (τ k)) ω=
        H k ω*(M (min t (τ (k+1))) ω-M (min t (τ k)) ω) := by
  let σ := fun j => min t (τ j)
  have hs : Monotone σ := fun i j hij => min_le_min le_rfl (hτ hij)
  have he (j : ℕ) : elementaryMartingaleProcess M τ H N (σ j) ω=
      elementaryMartingaleProcess M σ H N (σ j) ω := by
    have hh := elementaryMartingaleProcess_stopped_grid M τ H N t (σ j) ω
    simpa only [σ,← min_assoc,min_self] using hh
  change elementaryMartingaleProcess M τ H N (σ (k+1)) ω-
    elementaryMartingaleProcess M τ H N (σ k) ω=_
  rw [he,he]
  exact elementaryMartingaleProcess_grid_increment M σ hs H N k hk ω

/-- Associativity on the same grid holds at every time, not just its endpoint. -/
theorem elementaryMartingaleProcess_same_grid_comp {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H G : ℕ → Ω → ℝ) (N : ℕ) (t : ι) (ω : Ω) :
    elementaryMartingaleProcess (elementaryMartingaleProcess M τ H N) τ G N t ω=
      elementaryMartingaleProcess M τ (fun k ω => G k ω*H k ω) N t ω := by
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [elementaryMartingaleSegment]
  rw [elementaryMartingaleProcess_partial_cell M τ hτ H N k (Finset.mem_range.mp hk) t ω]
  ring

theorem elementaryMartingaleProcess_same_grid_inverse {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H G : ℕ → Ω → ℝ) (N : ℕ)
    (hrecip : ∀ k<N,∀ ω,G k ω*H k ω=1) (t : ι) (ω : Ω) :
    elementaryMartingaleProcess (elementaryMartingaleProcess M τ H N) τ G N t ω=
      M (min t (τ N)) ω-M (min t (τ 0)) ω := by
  rw [elementaryMartingaleProcess_same_grid_comp M τ hτ H G N t ω]
  simp only [elementaryMartingaleProcess,elementaryMartingaleSegment]
  calc
    _ = ∑ k∈Finset.range N,(M (min t (τ (k+1))) ω-M (min t (τ k)) ω) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrecip k (Finset.mem_range.mp hk) ω,one_mul]
    _ = _ := Finset.sum_range_sub (fun k => M (min t (τ k)) ω) N

/-- Linearity in the integrator is a pointwise finite-sum identity. -/
theorem elementaryMartingaleProcess_sub_integrator {Ω ι : Type*} [LinearOrder ι]
    (M W : ι → Ω → ℝ) (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ)
    (t : ι) (ω : Ω) :
    elementaryMartingaleProcess W τ H N t ω-elementaryMartingaleProcess M τ H N t ω=
      elementaryMartingaleProcess (fun u ω => W u ω-M u ω) τ H N t ω := by
  simp only [elementaryMartingaleProcess,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [elementaryMartingaleSegment]
  ring

end
end LSV
