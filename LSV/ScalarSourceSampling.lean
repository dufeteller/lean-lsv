import LSV.ActualLimitSourceFields
import LSV.AssociatedPriceSampling

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarCurve

def sampledScalarField (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) => F (g.time (n+1) i.succ,tx.2)) tx.1

theorem sampledScalarField_measurable (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) : Measurable (g.sampledScalarField n F) := by
  have hm := finiteCellStep_parameter_measurable (g.tau (n+1))
    (fun i : Fin (n+1) => fun z : ℝ × ℝ => F (g.time (n+1) i.succ,z.1)) (fun i =>
    (hF.comp (continuous_const.prodMk continuous_fst)).measurable)
  exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a:=(0:ℝ)))))

theorem sampledScalarField_bounds_tendsto (g : SmoothPeriodicScalarCurve)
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
    have hm := (SelectedFiniteDensitySequence.time_mesh_tendsto (g:=g)).eventually (eventually_le_nhds hδ)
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

def averagedScalarField (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) =>
    timeAverage (g.time (n+1) i.castSucc) (g.time (n+1) i.succ) F tx.2) tx.1

theorem averagedScalarField_measurable (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) : Measurable (g.averagedScalarField n F) :=
  by
  have hm := finiteCellStep_parameter_measurable (g.tau (n+1))
    (fun i : Fin (n+1) => fun z : ℝ × ℝ => timeAverage (g.time (n+1) i.castSucc) (g.time (n+1) i.succ) F z.1)
    (fun i => ((timeAverage_smooth _ _ F hF).continuous.comp continuous_fst).measurable)
  exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a:=(0:ℝ)))))

/-- Actual time averages, including spatial derivatives of aq, are consistent
on the auxiliary smooth torus. Constants come from primitive compact bounds. -/
theorem grid_timeAverage_consistency (g : SmoothPeriodicScalarCurve)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) g.initial.Lx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (hN : 0<N) (i : Fin N) x,
      |timeAverage (g.time N i.castSucc) (g.time N i.succ) F x-F (g.time N i.succ,x)| ≤ C*g.tau N := by
  obtain ⟨B,hB,hd⟩ := periodic_cylinder_abs_bound g.T g.initial.Lx g.initial.hLx
    (partialX F) (smooth_partialX _ hF).continuous (partialX_spatial_periodic F hF _ hper)
  refine ⟨B,hB,?_⟩
  intro N hN i x
  let l := g.time N i.castSucc
  let r := g.time N i.succ
  have hlr : l<r := g.time_increasing N hN i
  have hosc (s : ℝ) (hs : s ∈ Icc l r) : |F (s,x)-F (r,x)| ≤ B*g.tau N := by
    have hder (u : ℝ) (_ : u ∈ Icc l r) :=
      (smooth_slice_derivative_x F hF u x).hasDerivWithinAt (s:=Icc l r)
    have hbound (u : ℝ) (hu : u ∈ Icc l r) : ‖partialX F (u,x)‖ ≤ B :=
      hd u ⟨(g.time_mem N hN i.castSucc).1.trans hu.1,
        hu.2.trans (g.time_mem N hN i.succ).2⟩ x
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc l r)
      (show r ∈ Icc l r from ⟨hlr.le,le_rfl⟩) hs
    have hdist : |s-r| ≤ r-l := by rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1]
    calc
      _ ≤ B*|s-r| := by simpa only [Real.norm_eq_abs] using hh
      _ ≤ B*(r-l) := mul_le_mul_of_nonneg_left hdist hB
      _ = _ := by rw [g.time_step N i]
  have hh := compact_time_average_bounds l r (F (r,x)-B*g.tau N) (F (r,x)+B*g.tau N)
    hlr (fun s => F (s,x)) (hF.continuous.comp (continuous_id.prodMk continuous_const))
    (fun s hs => by have h := abs_le.mp (hosc s hs); constructor <;> linarith)
  change |(∫ s in Icc l r, F (s,x))/(r-l)-F (r,x)| ≤ _
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem averagedScalarField_ae_tendsto (g : SmoothPeriodicScalarCurve)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) g.initial.Lx) :
    ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
      Tendsto (fun n => g.averagedScalarField n F tx) atTop (𝓝 (F tx)) := by
  obtain ⟨C,_,hb⟩ := g.grid_timeAverage_consistency F hF hper
  obtain ⟨_,_,_,hs⟩ := g.sampledScalarField_bounds_tendsto F hF.continuous
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs,ht] with tx hst htt
  have he : Tendsto (fun n => g.averagedScalarField n F tx-g.sampledScalarField n F tx) atTop (𝓝 0) := by
    have hbound (n : ℕ) : ‖g.averagedScalarField n F tx-g.sampledScalarField n F tx‖ ≤ C*g.tau (n+1) := by
      have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
        rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
      obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ htime
      unfold averagedScalarField sampledScalarField
      simp_rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
      simpa only [Real.norm_eq_abs] using hb (n+1) (Nat.succ_pos n) i tx.2
    exact squeeze_zero_norm hbound
      (by simpa using (SelectedFiniteDensitySequence.time_mesh_tendsto (g:=g)).const_mul C)
  have hh := he.add hst
  simpa only [sub_add_cancel,zero_add] using hh
end SmoothPeriodicScalarCurve
end
end LSV
