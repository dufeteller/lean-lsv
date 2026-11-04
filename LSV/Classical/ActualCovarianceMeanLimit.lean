import LSV.ActualCovarianceMeanLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualEntropyKLimit

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def covarianceMeanField (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1))
    (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).n tx.2) tx.1

def limitCovarianceMeanField (L : S.StrongDensityLimit) (tx : ℝ × ℝ) : ℝ :=
  S.limitSourceMoment L (fun w => g.timeV w*g.timeLogX w) tx /
    S.limitSourceMoment L g.timeV tx

theorem covarianceMeanField_actual_moments (n : ℕ) :
    ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      S.covarianceMeanField n tx =
        S.sourceMoment n (fun w => g.timeV w*g.timeLogX w) tx /
          S.sourceMoment n g.timeV tx := by
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with tx htt
  have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) tx.1 htime
  rw [covarianceMeanField,finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i _ hi]
  exact S.covariance_mean_same_density_on_cell n i tx hi

/-- The n-field of the finite entropy Hx source is identified in L1 along
the SAME selected sequence. In particular its limit is not a new independent
field supplied to the variational entropy theorem. -/
theorem actual_covariance_mean_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitCovarianceMeanField L) (activePriceMeasure g.T g.initial.Lx) ∧
      Tendsto (fun n => ∫ tx,
        |S.covarianceMeanField (L.index n) tx-S.limitCovarianceMeanField L tx|
        ∂activePriceMeasure g.T g.initial.Lx) atTop (𝓝 0) := by
  have hraw := S.actual_source_moments_L1 hg L
  obtain ⟨lo,hlo,hb⟩ := S.sourceMoment_variance_positive_lower hg
  have hVL : Continuous (fun w => g.timeV w*g.timeLogX w) :=
    hg.V.continuous.mul (g.smooth_timeLogX hg).continuous
  have hh := positive_moment_quotient_L1
    (fun n => S.sourceMoment (L.index n) g.timeV)
    (fun n => S.sourceMoment (L.index n) (fun w => g.timeV w*g.timeLogX w))
    (S.limitSourceMoment L g.timeV)
    (S.limitSourceMoment L (fun w => g.timeV w*g.timeLogX w)) lo
    (fun n => S.sourceMoment_integrable g.timeV hg.V.continuous _)
    (fun n => S.sourceMoment_integrable _ hVL _) hraw.1.1 hraw.2.2.1 hlo
    (fun n => hb _) hraw.1.2 hraw.2.2.2
  refine ⟨hh.1,?_⟩
  have he (n : ℕ) : (∫ tx,
      |S.covarianceMeanField (L.index n) tx-S.limitCovarianceMeanField L tx|
      ∂activePriceMeasure g.T g.initial.Lx) =
      ∫ tx, |S.sourceMoment (L.index n) (fun w => g.timeV w*g.timeLogX w) tx /
        S.sourceMoment (L.index n) g.timeV tx -
        S.limitSourceMoment L (fun w => g.timeV w*g.timeLogX w) tx /
        S.limitSourceMoment L g.timeV tx| ∂activePriceMeasure g.T g.initial.Lx := by
    apply integral_congr_ae
    exact (S.covarianceMeanField_actual_moments (L.index n)).mono
      (fun tx htx => by dsimp only; rw [htx]; rfl)
  simpa only [he] using hh.2
end ClassicalSelectedFiniteDensitySequence

end
end LSV
