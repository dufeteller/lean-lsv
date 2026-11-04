import LSV.ActualEntropyUniformBudget

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Compact smooth time tests have a Lipschitz constant derived internally. -/
theorem scalarCompactTest_lipschitz (φ : scalarCompactTests) :
    ∃ K : NNReal, LipschitzWith K (φ : ℝ → ℝ) := by
  have hd := φ.property.1.continuous_deriv (by simp : (1:ℕ∞)≤∞)
  obtain ⟨B,hB⟩ := (φ.property.2.deriv.isCompact_range hd).exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (Set.range (deriv (φ : ℝ → ℝ))))
  let K : NNReal := ⟨max B 0,le_max_right _ _⟩
  refine ⟨K,lipschitzWith_of_nnnorm_deriv_le
    (φ.property.1.differentiable (by simp)) (fun t => ?_)⟩
  apply NNReal.coe_le_coe.mp
  exact (hB _ (mem_range_self t)).trans (le_max_left B 0)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def entropy (n : ℕ) : ℝ → ℝ := (S.trajectory n).gridEntropy
def entropyDissipation (n : ℕ) : ℝ → ℝ := (S.trajectory n).gridDissipation
def entropySource (n : ℕ) : ℝ → ℝ := (S.trajectory n).gridEntropySource

/-- The actual selected approximations satisfy the distributional entropy
estimate with a residual O(tau). Its uniform constant is DERIVED from the
same solved trajectories; the Lipschitz bound belongs only to the test. -/
theorem selected_entropy_distribution_estimate (hg : g.SmoothFactorTimeProfile) :
    ∃ C : ℝ, 0≤C ∧ ∀ φ : scalarCompactTests,
      tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T → (∀ t, 0≤φ t) →
      ∃ K : NNReal, LipschitzWith K (φ : ℝ → ℝ) ∧ ∀ n,
        -(∫ t, deriv (φ : ℝ → ℝ) t*S.entropy n t)+
          ((1-g.rhoStar)/8)*(∫ t, φ t*S.entropyDissipation n t) ≤
          (∫ t, φ t*S.entropySource n t)+(K:ℝ)*g.tau (n+1)*C := by
  obtain ⟨C,hC,hbudget⟩ := S.actual_entropy_total_budget hg
  refine ⟨C,hC,?_⟩
  intro φ hs hp
  obtain ⟨K,hK⟩ := scalarCompactTest_lipschitz φ
  refine ⟨K,hK,?_⟩
  intro n
  have hs' : tsupport (φ : ℝ → ℝ) ⊆
      Ioo 0 (((n+1:ℕ):ℝ)*(g.toScalarGrid (n+1) (Nat.succ_pos n)).tau) := by
    change tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 (((n+1:ℕ):ℝ)*g.tau (n+1))
    rw [g.total_grid_time (n+1) (Nat.succ_pos n)]
    exact hs
  have hh := (S.trajectory n).actual_entropy_distribution_residual
    (diagonalPenalty_positive n).le φ hs' hp K hK
  have hb := mul_le_mul_of_nonneg_left (hbudget n)
    (mul_nonneg K.coe_nonneg (g.tau_positive (n+1) (Nat.succ_pos n)).le)
  change -(∫ t, deriv (φ : ℝ → ℝ) t*S.entropy n t)+
    ((1-g.rhoStar)/8)*(∫ t, φ t*S.entropyDissipation n t) ≤ _ at hh
  change (K:ℝ)*g.tau (n+1)*_≤(K:ℝ)*g.tau (n+1)*C at hb
  apply hh.trans
  change (∫ t, φ t*S.entropySource n t)+(K:ℝ)*g.tau (n+1)*
    ((∑ i : Fin (n+1), g.tau (n+1)*|((S.trajectory n).D i.succ).entropySource g.rhoStar|)+
    ((1-g.rhoStar)/8)*(∑ i : Fin (n+1), g.tau (n+1)*|((S.trajectory n).D i.succ).dissipation|)) ≤ _
  linarith

/-- The derived residual tends to zero along the actual time meshes. -/
theorem selected_entropy_residual_tendsto (K : NNReal) (C : ℝ) :
    Tendsto (fun n => (K:ℝ)*g.tau (n+1)*C) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul] using ((SelectedFiniteDensitySequence.time_mesh_tendsto (g:=g)).const_mul (K:ℝ)).mul_const C

/-- Fixed-test raccord with the ALREADY CONSTRUCTED density subsequence.
The distribution estimate and vanishing residual are derived above. The
entropy/source test convergence and variational field convergence remain
explicit analytic proof obligations; this lemma does not assume or claim
that strong L1 density convergence alone has established them. -/
theorem selected_entropy_variational_test_limit {Φ : Type*} [Nonempty Φ]
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T)
    (hp : ∀ t, 0≤φ t) (E G : ℝ) (Qn : ℕ → Φ → ℝ) (Q : Φ → ℝ)
    (hE : Tendsto (fun n => -(∫ t, deriv (φ : ℝ → ℝ) t*S.entropy (L.index n) t)) atTop (𝓝 E))
    (hG : Tendsto (fun n => ∫ t, φ t*S.entropySource (L.index n) t) atTop (𝓝 G))
    (hQ : ∀ ψ, Tendsto (fun n => Qn n ψ) atTop (𝓝 (Q ψ)))
    (hdual : ∀ n ψ, Qn n ψ≤∫ t, φ t*S.entropyDissipation (L.index n) t) :
    E+((1-g.rhoStar)/8)*sSup (Set.range Q)≤G := by
  obtain ⟨C,hC,hest⟩ := S.selected_entropy_distribution_estimate hg
  obtain ⟨K,hK,hn⟩ := hest φ hs hp
  have herr := (selected_entropy_residual_tendsto (g:=g) K C).comp L.strict_index.tendsto_atTop
  apply variational_entropy_limit
    (fun n => -(∫ t, deriv (φ : ℝ → ℝ) t*S.entropy (L.index n) t))
    (fun n => ∫ t, φ t*S.entropySource (L.index n) t)
    (fun n => ∫ t, φ t*S.entropyDissipation (L.index n) t)
    (fun n => (K:ℝ)*g.tau (L.index n+1)*C) E G ((1-g.rhoStar)/8) Qn Q
    (by linarith [g.rhoStar_lt_one]) hE hG herr hQ hdual
  exact fun n => hn (L.index n)

end SelectedFiniteDensitySequence
end
end LSV
