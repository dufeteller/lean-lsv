import LSV.ScalarSourceSampling
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualLimitSourceFields
import LSV.Classical.AssociatedPriceSampling

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

def sampledScalarField (g : ClassicalPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) => F (g.time (n+1) i.succ,tx.2)) tx.1

theorem sampledScalarField_measurable (g : ClassicalPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) : Measurable (g.sampledScalarField n F) := by
  have hm := finiteCellStep_parameter_measurable (g.tau (n+1))
    (fun i : Fin (n+1) => fun z : ℝ × ℝ => F (g.time (n+1) i.succ,z.1)) (fun i =>
    (hF.comp (continuous_const.prodMk continuous_fst)).measurable)
  exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a:=(0:ℝ)))))

theorem sampledScalarField_bounds_tendsto (g : ClassicalPeriodicScalarCurve)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx, |g.sampledScalarField n F tx| ≤ C) ∧
      (∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
        Tendsto (fun n => g.sampledScalarField n F tx) atTop (𝓝 (F tx))) := by
  let G : ℝ × (ℝ × ℝ) → ℝ := fun w => F (w.1,w.2.1)
  have hG : Continuous G := hF.comp (continuous_fst.prodMk continuous_snd.fst)
  obtain ⟨C,hC,hb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly G hG
  have htx : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T ∧ tx.2 ∈ Icc 0 g.initial.Lx :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hy : (0:ℝ) ∈ Icc 0 g.initial.Ly := ⟨le_rfl,g.initial.hLy.le⟩
  refine ⟨C,hC,?_,?_⟩
  · intro n
    filter_upwards [htx] with tx hx
    have ht : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact hx.1
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
    rw [sampledScalarField,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
    exact hb (g.time (n+1) i.succ,(tx.2,0)) ⟨g.time_mem _ (Nat.succ_pos n) _,⟨hx.2,hy⟩⟩
  · filter_upwards [htx] with tx hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := g.continuous_coefficient_cell_modulus G hG (ε/2) (half_pos hε)
    have hm := (ClassicalSelectedFiniteDensitySequence.time_mesh_tendsto (g:=g)).eventually (eventually_le_nhds hδ)
    filter_upwards [hm] with n hn
    have ht : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact hx.1
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
    have hh := hmod (n+1) (Nat.succ_pos n) hn i tx.1 hi (tx.2,0) ⟨hx.2,hy⟩
    have he : ((i.val:ℝ)+1)*g.tau (n+1)=g.time (n+1) i.succ := by
      simp only [time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    rw [he] at hh
    rw [sampledScalarField,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi,Real.dist_eq]
    exact hh.trans_lt (by linarith)

def averagedScalarField (g : ClassicalPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) =>
    timeAverage (g.time (n+1) i.castSucc) (g.time (n+1) i.succ) F tx.2) tx.1

/-- Compact time averaging requires continuity, not a time derivative. -/
theorem averagedScalarField_measurable (g : ClassicalPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) : Measurable (g.averagedScalarField n F) := by
  have hc (l r : ℝ) : Continuous (timeAverage l r F) := by
    exact (continuous_parametric_integral_of_continuous (μ := volume) (f := fun x t : ℝ => F (t,x))
      (hF.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc).div_const (r-l)
  have hm := finiteCellStep_parameter_measurable (g.tau (n+1))
    (fun i : Fin (n+1) => fun z : ℝ × ℝ => timeAverage (g.time (n+1) i.castSucc) (g.time (n+1) i.succ) F z.1)
    (fun i => ((hc _ _).comp continuous_fst).measurable)
  exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a:=(0:ℝ)))))

/-- Uniform continuity on the active cylinder is sufficient for consistency
of the actual time averages, including the continuous spatial jets of aq. -/
theorem averagedScalarField_ae_tendsto (g : ClassicalPeriodicScalarCurve)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
      Tendsto (fun n => g.averagedScalarField n F tx) atTop (𝓝 (F tx)) := by
  have htx : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T ∧ tx.2 ∈ Icc 0 g.initial.Lx :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [htx] with tx hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := Icc 0 g.T ×ˢ Icc 0 g.initial.Lx
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) (ε/2) (half_pos hε)
  have hm := (ClassicalSelectedFiniteDensitySequence.time_mesh_tendsto (g:=g)).eventually
    (Iio_mem_nhds hδ)
  filter_upwards [hm] with n hn
  have ht : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact hx.1
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
  let l := g.time (n+1) i.castSucc
  let r := g.time (n+1) i.succ
  have hlr : l<r := g.time_increasing _ (Nat.succ_pos n) i
  have hit : l<tx.1 ∧ tx.1≤r := by
    simpa only [l,r,time,gridTimeCell,Set.mem_Ioc,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] using hi
  have hosc (s : ℝ) (hs : s∈Icc l r) : |F (s,tx.2)-F tx|≤ε/2 := by
    have hst : s ∈ Icc 0 g.T := ⟨(g.time_mem _ (Nat.succ_pos n) i.castSucc).1.trans hs.1,
      hs.2.trans (g.time_mem _ (Nat.succ_pos n) i.succ).2⟩
    have hdist : dist (s,tx.2) tx < δ := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg _)]
      have hle : |s-tx.1|≤r-l := abs_le.mpr ⟨by linarith [hs.1,hit.2],by linarith [hs.2,hit.1]⟩
      have hstep : r-l=g.tau (n+1) := g.time_step _ i
      exact hle.trans_lt (hstep ▸ hn)
    exact (hmod (s,tx.2) ⟨hst,hx.2⟩ tx ⟨⟨hx.1.1.le,hx.1.2⟩,hx.2⟩ hdist).le
  have hb := compact_time_average_bounds l r (F tx-ε/2) (F tx+ε/2) hlr
    (fun s => F (s,tx.2)) (hF.comp (continuous_id.prodMk continuous_const))
    (fun s hs => by have h := abs_le.mp (hosc s hs); constructor <;> linarith)
  rw [averagedScalarField,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi,
    Real.dist_eq]
  have he : |timeAverage l r F tx.2-F tx|≤ε/2 := by
    dsimp only [timeAverage,timeSliceIntegral]
    exact abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  exact he.trans_lt (by linarith)
end ClassicalPeriodicScalarCurve
end
end LSV
