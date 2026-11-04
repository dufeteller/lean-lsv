import LSV.ActualEntropyDistributionResidual

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace TorusLSVData
/-- All three actual entropy sources are nonnegative, including the
conditional centering source J. -/
theorem entropySource_nonnegative (d : TorusLSVData) (ρ : ℝ) (hρ : ρ<1) :
    0≤d.entropySource ρ := by
  have hH : 0≤d.sourceH := by
    apply integral_nonneg
    intro x
    apply integral_nonneg
    intro y
    exact mul_nonneg (d.pp (x,y)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hJ : 0≤d.sourceJ := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (div_nonneg (mul_nonneg (d.q_pos x).le (sq_nonneg _)) (d.pa x).le)
      (d.conditional_centering_estimates x).1
  have hX : 0≤d.sourceHx := by
    apply integral_nonneg
    intro x
    apply integral_nonneg
    intro y
    exact mul_nonneg (mul_nonneg (d.aw_pos (x,y)).le (d.pp (x,y)).le) (sq_nonneg _)
  exact div_nonneg (by linarith : 0≤2*d.sourceH+d.sourceJ/2+d.sourceHx/2) (by linarith)
end TorusLSVData

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The exact trajectories selected earlier have a uniform total entropy
source plus dissipation budget. It is DERIVED from their finite steps,
source envelopes and the probability entropy lower bound. -/
theorem actual_entropy_total_budget (hg : g.SmoothFactorTimeProfile) :
    ∃ C : ℝ, 0≤C ∧ ∀ n,
      (∑ i : Fin (n+1), g.tau (n+1)*
        |((S.trajectory n).D i.succ).entropySource g.rhoStar|)+
      ((1-g.rhoStar)/8)*(∑ i : Fin (n+1), g.tau (n+1)*
        |((S.trajectory n).D i.succ).dissipation|) ≤ C := by
  obtain ⟨G,hG,hsrc⟩ := g.solved_grid_sources_uniform hg
  let C := g.initial.conditionalEntropy+Real.log g.initial.Ly+2*g.T*G
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro n
  let s := S.trajectory n
  let τ := g.tau (n+1)
  let c := (1-g.rhoStar)/8
  have hτ : 0<τ := g.tau_positive (n+1) (Nat.succ_pos n)
  have hSrc : ∀ i : Fin (n+1), (s.D i.succ).entropySource g.rhoStar ≤ G :=
    hsrc (n+1) (Nat.succ_pos n) n (diagonalPenalty n) s.D s.steps
  have hsteps : ∀ i : Fin (n+1),
      (s.D i.succ).conditionalEntropy-(s.D i.castSucc).conditionalEntropy+
      τ*c*(s.D i.succ).dissipation ≤ τ*G := by
    intro i
    have he := s.actual_grid_entropy_increment (diagonalPenalty_positive n).le i
    have hb := mul_le_mul_of_nonneg_left (hSrc i) hτ.le
    change _ ≤ τ*(s.D i.succ).entropySource g.rhoStar at he
    exact he.trans hb
  have he := finite_grid_energy_sum (fun k => (s.D k).conditionalEntropy)
    (fun _ => 0) (fun i => τ*c*(s.D i.succ).dissipation) τ G (by simpa using hsteps)
  simp only [Finset.sum_const_zero,zero_add,s.initial_eq] at he
  have hmass : (∫ x in Icc 0 (s.D (Fin.last (n+1))).Lx,
      (s.D (Fin.last (n+1))).q x)=1 := by
    rw [(s.profile _).1,(s.profile _).2.2]
    exact (g.toScalarGrid (n+1) (Nat.succ_pos n)).mass_q _
  have hlower := (s.D (Fin.last (n+1))).shiftedConditionalEntropy_nonnegative
  dsimp [TorusLSVData.shiftedConditionalEntropy] at hlower
  rw [hmass,one_mul,(s.profile _).2.1] at hlower
  have hsumG : (∑ i : Fin (n+1), τ*|(s.D i.succ).entropySource g.rhoStar|)≤g.T*G := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hSrc i) hτ.le)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    rw [← mul_assoc,g.total_grid_time (n+1) (Nat.succ_pos n)] at hh
    simpa only [abs_of_nonneg ((s.D _).entropySource_nonnegative g.rhoStar g.rhoStar_lt_one)] using hh
  have hsumD : c*(∑ i : Fin (n+1), τ*|(s.D i.succ).dissipation|)=
      ∑ i : Fin (n+1), τ*c*(s.D i.succ).dissipation := by
    simp_rw [abs_of_nonneg (s.D _).dissipation_nonnegative]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  change _+c*(∑ i : Fin (n+1), τ*|(s.D i.succ).dissipation|)≤max C 0
  rw [hsumD]
  have ht : ((n+1:ℕ):ℝ)*τ=g.T := g.total_grid_time (n+1) (Nat.succ_pos n)
  change (∑ i : Fin (n+1), τ*c*(s.D i.succ).dissipation) ≤
    g.initial.conditionalEntropy-(s.D (Fin.last (n+1))).conditionalEntropy+
      ((n+1:ℕ):ℝ)*τ*G at he
  change 0≤(s.D (Fin.last (n+1))).conditionalEntropy+Real.log g.initial.Ly at hlower
  have hright : (∑ i : Fin (n+1), τ*|(s.D i.succ).entropySource g.rhoStar|)+
      (∑ i : Fin (n+1), τ*c*(s.D i.succ).dissipation)≤C := by dsimp [C]; nlinarith
  exact hright.trans (le_max_left C 0)
end SelectedFiniteDensitySequence
end
end LSV
