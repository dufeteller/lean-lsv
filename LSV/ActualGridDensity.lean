import LSV.FiniteCellInterpolation

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The actual density of the finite trajectory, constant on its true time
cells and zero outside them. The construction uses no limiting density. -/
def gridDensity (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).p z) t

theorem gridDensity_on_cell (s : g.FiniteFourierTrajectory m κ) (i : Fin N) (t : ℝ)
    (ht : t ∈ gridTimeCell g.tau i) : s.gridDensity t=(s.D i.succ).p := by
  funext z
  exact finiteCellStep_on_cell g.tau g.positive_tau _ i t ht

theorem gridDensity_outside (s : g.FiniteFourierTrajectory m κ) (t : ℝ)
    (ht : t ∉ Ioc 0 ((N:ℝ)*g.tau)) : s.gridDensity t=(fun _ => 0) := by
  funext z
  exact finiteCellStep_outside g.tau g.positive_tau.le _ t ht

theorem gridDensity_nonnegative (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) :
    0 ≤ s.gridDensity t z :=
  finiteCellStep_nonnegative g.tau _ (fun i => (s.D i.succ).pp z |>.le) t

theorem gridDensity_measurable (s : g.FiniteFourierTrajectory m κ) :
    Measurable (fun w : ℝ × (ℝ × ℝ) => s.gridDensity w.1 w.2) := by
  unfold gridDensity finiteCellStep
  apply Finset.measurable_sum
  intro i _
  have hset : MeasurableSet {w : ℝ × (ℝ × ℝ) | w.1 ∈ gridTimeCell g.tau i} :=
    measurableSet_Ioc.preimage measurable_fst
  have hp : Measurable (fun w : ℝ × (ℝ × ℝ) => (s.D i.succ).p w.2) :=
    (s.D i.succ).sp.continuous.measurable.comp measurable_snd
  exact hp.piecewise hset measurable_const

theorem gridDensity_smooth_slice (s : g.FiniteFourierTrajectory m κ) (t : ℝ) :
    ContDiff ℝ ∞ (s.gridDensity t) := by
  by_cases ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
    rw [s.gridDensity_on_cell i t hi]
    exact (s.D i.succ).sp
  · rw [s.gridDensity_outside t ht]
    exact contDiff_const

theorem gridDensity_periodic_slice (s : g.FiniteFourierTrajectory m κ) (t : ℝ) :
    PeriodicXY (s.gridDensity t) g.initial.Lx g.initial.Ly := by
  by_cases ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
    rw [s.gridDensity_on_cell i t hi,← (s.profile i.succ).1,← (s.profile i.succ).2.1]
    exact (s.D i.succ).per_p
  · rw [s.gridDensity_outside t ht]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- Any zero-preserving slice functional commutes with this actual step
interpolation. It applies to mass, moments, gradient norms and spatial
translation norms, without postulating their integral formulas. -/
theorem gridDensity_functional (s : g.FiniteFourierTrajectory m κ)
    (K : (ℝ × ℝ → ℝ) → ℝ) (hK : K (fun _ => 0)=0) (t : ℝ) :
    K (s.gridDensity t)=finiteCellStep g.tau (fun i => K (s.D i.succ).p) t := by
  by_cases ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
    rw [s.gridDensity_on_cell i t hi,finiteCellStep_on_cell g.tau g.positive_tau _ i t hi]
  · rw [s.gridDensity_outside t ht,hK,finiteCellStep_outside g.tau g.positive_tau.le _ t ht]

theorem gridDensity_functional_integrable (s : g.FiniteFourierTrajectory m κ)
    (K : (ℝ × ℝ → ℝ) → ℝ) (hK : K (fun _ => 0)=0) :
    Integrable (fun t => K (s.gridDensity t)) volume := by
  have he : (fun t => K (s.gridDensity t))=finiteCellStep g.tau (fun i => K (s.D i.succ).p) :=
    funext (s.gridDensity_functional K hK)
  rw [he]
  exact finiteCellStep_integrable _ _

theorem gridDensity_functional_integral (s : g.FiniteFourierTrajectory m κ)
    (K : (ℝ × ℝ → ℝ) → ℝ) (hK : K (fun _ => 0)=0) :
    (∫ t, K (s.gridDensity t))=∑ i : Fin N, g.tau*K (s.D i.succ).p := by
  simp_rw [s.gridDensity_functional K hK]
  exact finiteCellStep_integral g.tau g.positive_tau.le _

theorem gridDensity_mass (s : g.FiniteFourierTrajectory m κ) (t : ℝ)
    (ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)) :
    rectIntegral g.initial.Lx g.initial.Ly (fun x y => s.gridDensity t (x,y))=1 := by
  obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
  rw [s.gridDensity_on_cell i t hi]
  exact s.mass i.succ

/-- The earlier jump moments are now identified with moments of the SAME
piecewise constant density on the whole active time interval. -/
theorem gridDensity_moment (s : g.FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ)
    (t : ℝ) (ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)) :
    densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ=s.momentInterpolant φ t := by
  obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
  rw [s.gridDensity_on_cell i t hi,s.momentInterpolant_on_cell φ i t hi.1 hi.2]
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
