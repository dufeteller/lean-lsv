import LSV.ActualSourceMomentIdentification
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualConditionalSourceMoments

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Normalized sampled moment of an actual solved finite density. -/
def sourceMoment (n : ℕ) (F : ℝ × (ℝ × ℝ) → ℝ) (tx : ℝ × ℝ) : ℝ :=
  (∫ y in Icc 0 g.initial.Ly,
    (S.trajectory n).gridSampledProduct F tx.1 (tx.2,y))/g.sampledMarginal (n+1) tx

def limitSourceMoment (L : S.StrongDensityLimit)
    (F : ℝ × (ℝ × ℝ) → ℝ) (tx : ℝ × ℝ) : ℝ :=
  (∫ y in Icc 0 g.initial.Ly,
    F (tx.1,(tx.2,y))*L.density (tx.1,(tx.2,y)))/g.q tx

theorem sourceMoment_on_cell (n : ℕ) (F : ℝ × (ℝ × ℝ) → ℝ)
    (i : Fin (n+1)) (tx : ℝ × ℝ) (ht : tx.1 ∈ gridTimeCell (g.tau (n+1)) i) :
    S.sourceMoment n F tx =
      (∫ y in Icc 0 g.initial.Ly,
        F (g.time (n+1) i.succ,(tx.2,y))*((S.trajectory n).D i.succ).p (tx.2,y))/
        ((S.trajectory n).D i.succ).q tx.2 := by
  have he : ((i.val:ℝ)+1)*g.tau (n+1)=g.time (n+1) i.succ := by
    simp only [ClassicalPeriodicScalarCurve.time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  have hq : ((S.trajectory n).D i.succ).q tx.2=g.q (g.time (n+1) i.succ,tx.2) := by
    rw [(S.trajectory n).profile i.succ |>.2.2]
    rfl
  unfold sourceMoment PeriodicScalarGrid.FiniteFourierTrajectory.gridSampledProduct
    ClassicalPeriodicScalarCurve.sampledMarginal
  change (∫ y in Icc 0 g.initial.Ly,
    finiteCellStep (g.tau (n+1)) (fun j => F (((j.val:ℝ)+1)*g.tau (n+1),(tx.2,y))*
      ((S.trajectory n).D j.succ).p (tx.2,y)) tx.1) /
    finiteCellStep (g.tau (n+1)) (fun j => g.q (g.time (n+1) j.succ,tx.2)) tx.1 = _
  simp_rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i _ ht]
  rw [he,hq]

/-- All three raw moments used by J and Hx converge along the ORIGINAL
selected index, for the SAME L.density. Their convergence is derived from
strong density convergence, primitive smoothness and the constructed q. -/
theorem actual_source_moments_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    let μ := activePriceMeasure g.T g.initial.Lx
    (Integrable (S.limitSourceMoment L g.timeV) μ ∧
      Tendsto (fun n => ∫ tx,
        |S.sourceMoment (L.index n) g.timeV tx-S.limitSourceMoment L g.timeV tx| ∂μ)
        atTop (𝓝 0)) ∧
    (Integrable (S.limitSourceMoment L (fun w => (g.timeV w)⁻¹)) μ ∧
      Tendsto (fun n => ∫ tx,
        |S.sourceMoment (L.index n) (fun w => (g.timeV w)⁻¹) tx-
          S.limitSourceMoment L (fun w => (g.timeV w)⁻¹) tx| ∂μ) atTop (𝓝 0)) ∧
    (Integrable (S.limitSourceMoment L (fun w => g.timeV w*g.timeLogX w)) μ ∧
      Tendsto (fun n => ∫ tx,
        |S.sourceMoment (L.index n) (fun w => g.timeV w*g.timeLogX w) tx-
          S.limitSourceMoment L (fun w => g.timeV w*g.timeLogX w) tx| ∂μ) atTop (𝓝 0)) := by
  exact ⟨S.actual_conditional_source_moment_L1 L g.timeV hg.V.continuous,
    S.actual_conditional_source_moment_L1 L (fun w => (g.timeV w)⁻¹)
      (hg.V.continuous.inv₀ (fun w => ne_of_gt ((g.coeff w.1).pV w.2))),
    S.actual_conditional_source_moment_L1 L (fun w => g.timeV w*g.timeLogX w)
      (hg.V.continuous.mul (g.smooth_timeLogX hg).continuous)⟩

theorem sourceMoment_variance_on_cell (n : ℕ) (i : Fin (n+1)) (tx : ℝ × ℝ)
    (ht : tx.1 ∈ gridTimeCell (g.tau (n+1)) i) :
    S.sourceMoment n g.timeV tx=((S.trajectory n).D i.succ).M tx.2 := by
  rw [S.sourceMoment_on_cell n g.timeV i tx ht]
  have hV : ((S.trajectory n).D i.succ).V=(g.coeff (g.time (n+1) i.succ)).V := by
    rw [(S.trajectory n).candidate_eq i]
    rfl
  have hLy := ((S.trajectory n).profile i.succ).2.1
  change _= (∫ y in Icc 0 ((S.trajectory n).D i.succ).Ly,
    ((S.trajectory n).D i.succ).V (tx.2,y)*((S.trajectory n).D i.succ).p (tx.2,y)) /
      ((S.trajectory n).D i.succ).q tx.2
  rw [hLy,hV]
  rfl

theorem sourceK_same_density_on_cell (n : ℕ) (i : Fin (n+1)) (tx : ℝ × ℝ)
    (ht : tx.1 ∈ gridTimeCell (g.tau (n+1)) i) :
    ((S.trajectory n).D i.succ).K tx.2 =
      S.sourceMoment n g.timeV tx * S.sourceMoment n (fun w => (g.timeV w)⁻¹) tx-1 := by
  rw [TorusLSVData.sourceK_conditional_moments,S.sourceMoment_variance_on_cell n i tx ht,
    S.sourceMoment_on_cell n (fun w => (g.timeV w)⁻¹) i tx ht]
  have hV : ((S.trajectory n).D i.succ).V=(g.coeff (g.time (n+1) i.succ)).V := by
    rw [(S.trajectory n).candidate_eq i]
    rfl
  rw [((S.trajectory n).profile i.succ).2.1,hV]
  rfl

theorem covariance_mean_same_density_on_cell (n : ℕ) (i : Fin (n+1)) (tx : ℝ × ℝ)
    (ht : tx.1 ∈ gridTimeCell (g.tau (n+1)) i) :
    ((S.trajectory n).D i.succ).n tx.2 =
      S.sourceMoment n (fun w => g.timeV w*g.timeLogX w) tx /
        S.sourceMoment n g.timeV tx := by
  rw [TorusLSVData.covariance_mean_raw_moments,
    S.sourceMoment_variance_on_cell n i tx ht,
    S.sourceMoment_on_cell n (fun w => g.timeV w*g.timeLogX w) i tx ht]
  have he : ∀ z, ((S.trajectory n).D i.succ).V z*((S.trajectory n).D i.succ).ellX z=
      g.timeV (g.time (n+1) i.succ,z)*g.timeLogX (g.time (n+1) i.succ,z) := by
    intro z
    rw [(S.trajectory n).candidate_eq i]
    rfl
  rw [((S.trajectory n).profile i.succ).2.1]
  simp_rw [he]
  rfl
end ClassicalSelectedFiniteDensitySequence

end
end LSV
