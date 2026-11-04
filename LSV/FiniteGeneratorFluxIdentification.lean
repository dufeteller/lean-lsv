import LSV.RemainingGeneratorFluxLimits

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

def gridPriceFlux (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).P z) t
def gridFactorDiffusionFlux (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).H z) t
def gridFactorDriftFlux (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).J z) t
end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The three remaining reconstructed products are exactly the P,H,J
fluxes of the solved finite equations on every actual active cell. -/
theorem associated_generator_fluxes_equal_finite (n : ℕ) (w : (ℝ × ℝ) × ℝ)
    (ht : w.1.1 ∈ Ioc 0 g.T) :
    S.associatedPriceFlux n w=(S.trajectory n).gridPriceFlux w.1.1 (w.1.2,w.2) ∧
    S.associatedFactorDiffusionFlux n w=(S.trajectory n).gridFactorDiffusionFlux w.1.1 (w.1.2,w.2) ∧
    S.associatedFactorDriftFlux n w=(S.trajectory n).gridFactorDriftFlux w.1.1 (w.1.2,w.2) := by
  let s := S.trajectory n
  have ht' : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact ht
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 ht'
  have ha : (s.D i.succ).a=(g.averagedCoeff (n+1) (Nat.succ_pos n) i).a := by rw [s.candidate_eq i]; rfl
  have he : (s.D i.succ).eta=(g.coeff (g.time (n+1) i.succ)).eta := by rw [s.candidate_eq i]; rfl
  have hb : (s.D i.succ).b=(g.coeff (g.time (n+1) i.succ)).b := by rw [s.candidate_eq i]; rfl
  have hp : S.associatedDensity n w=(s.D i.succ).p (w.1.2,w.2) :=
    congrFun (s.gridDensity_on_cell i w.1.1 hi) (w.1.2,w.2)
  refine ⟨?_,?_,?_⟩
  · unfold associatedPriceFlux
    rw [S.associated_flux_equals_finite_flux n w ht]
    unfold SmoothPeriodicScalarCurve.associatedAveragedPrice PeriodicScalarGrid.FiniteFourierTrajectory.gridCalibratedDensity
      PeriodicScalarGrid.FiniteFourierTrajectory.gridPriceFlux
    simp_rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi]
    simp_rw [finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi]
    change (g.averagedCoeff (n+1) (Nat.succ_pos n) i).a w.1.2*((s.D i.succ).w (w.1.2,w.2)*(s.D i.succ).p (w.1.2,w.2))=(s.D i.succ).P (w.1.2,w.2)
    unfold TorusLSVData.P TorusLSVData.aw
    rw [ha]
    ring
  · unfold associatedFactorDiffusionFlux
    rw [hp]
    unfold SmoothPeriodicScalarCurve.associatedSampledField SmoothPeriodicScalarCurve.sampledField
      PeriodicScalarGrid.FiniteFourierTrajectory.gridFactorDiffusionFlux
    simp_rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi]
    simp_rw [finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi]
    change ((g.coeff (g.time (n+1) i.succ)).eta w.2)^2*(s.D i.succ).p (w.1.2,w.2)=(s.D i.succ).H (w.1.2,w.2)
    unfold TorusLSVData.H
    rw [he]
  · unfold associatedFactorDriftFlux
    rw [hp]
    unfold SmoothPeriodicScalarCurve.associatedSampledField SmoothPeriodicScalarCurve.sampledField
      PeriodicScalarGrid.FiniteFourierTrajectory.gridFactorDriftFlux
    simp_rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi]
    simp_rw [finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi]
    change (g.coeff (g.time (n+1) i.succ)).b w.2*(s.D i.succ).p (w.1.2,w.2)=(s.D i.succ).J (w.1.2,w.2)
    unfold TorusLSVData.J
    rw [hb]
end SelectedFiniteDensitySequence
end
end LSV
