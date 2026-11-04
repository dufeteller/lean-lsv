import LSV.ActualEntropyKLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualSourceMomentBounds

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def entropyKField (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1))
    (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).K tx.2) tx.1

def limitEntropyKField (L : S.StrongDensityLimit) (tx : ℝ × ℝ) : ℝ :=
  S.limitSourceMoment L g.timeV tx *
    S.limitSourceMoment L (fun w => (g.timeV w)⁻¹) tx-1

theorem entropyKField_actual_moments (n : ℕ) :
    ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      S.entropyKField n tx =
        S.sourceMoment n g.timeV tx*S.sourceMoment n (fun w => (g.timeV w)⁻¹) tx-1 := by
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with tx htt
  have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) tx.1 htime
  rw [entropyKField,finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i _ hi]
  exact S.sourceK_same_density_on_cell n i tx hi

/-- K in the actual finite J source is identified strongly L1, for the SAME
limit density. Uniform moment bounds are derived from compact primitive V;
no K-convergence, K-bound or auxiliary a.e. limit is a theorem hypothesis. -/
theorem actual_entropyK_field_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitEntropyKField L) (activePriceMeasure g.T g.initial.Lx) ∧
      Tendsto (fun n => ∫ tx,
        |S.entropyKField (L.index n) tx-S.limitEntropyKField L tx|
        ∂activePriceMeasure g.T g.initial.Lx) atTop (𝓝 0) := by
  have hraw := S.actual_source_moments_L1 hg L
  obtain ⟨C,hC,hb⟩ := S.sourceMoment_uniform_bound g.timeV hg.V.continuous
  have hVi : Continuous (fun w => (g.timeV w)⁻¹) :=
    hg.V.continuous.inv₀ (fun w => ne_of_gt ((g.coeff w.1).pV w.2))
  have hprod := bounded_moment_product_L1
    (fun n => S.sourceMoment (L.index n) g.timeV)
    (fun n => S.sourceMoment (L.index n) (fun w => (g.timeV w)⁻¹))
    (S.limitSourceMoment L g.timeV) (S.limitSourceMoment L (fun w => (g.timeV w)⁻¹)) C
    (fun n => S.sourceMoment_integrable g.timeV hg.V.continuous _)
    (fun n => S.sourceMoment_integrable (fun w => (g.timeV w)⁻¹) hVi _)
    hraw.1.1 hraw.2.1.1 hC (fun n => hb _) hraw.1.2 hraw.2.1.2
  refine ⟨hprod.1.sub (integrable_const 1),?_⟩
  have he (n : ℕ) : (∫ tx,
      |S.entropyKField (L.index n) tx-S.limitEntropyKField L tx|
      ∂activePriceMeasure g.T g.initial.Lx) =
      ∫ tx, |S.sourceMoment (L.index n) g.timeV tx*
        S.sourceMoment (L.index n) (fun w => (g.timeV w)⁻¹) tx-
        S.limitSourceMoment L g.timeV tx*S.limitSourceMoment L (fun w => (g.timeV w)⁻¹) tx|
        ∂activePriceMeasure g.T g.initial.Lx := by
    apply integral_congr_ae
    filter_upwards [S.entropyKField_actual_moments (L.index n)] with tx htx
    rw [htx,limitEntropyKField]
    congr 1
    ring
  simpa only [he] using hprod.2
end ClassicalSelectedFiniteDensitySequence

end
end LSV
