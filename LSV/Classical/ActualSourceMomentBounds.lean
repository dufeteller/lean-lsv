import LSV.ActualSourceMomentBounds
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualSourceMomentIdentification

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Compact bounds of a primitive weight pass to its ACTUAL conditional
moment, uniformly over the solved finite systems. -/
theorem sourceMoment_uniform_bound (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      |S.sourceMoment n F tx| ≤ C := by
  obtain ⟨C,hC,hb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  refine ⟨C,hC,?_⟩
  intro n
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)
  have hx : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.2 ∈ Icc 0 g.initial.Lx := Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht,hx] with tx htt hxt
  have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) tx.1 htime
  rw [S.sourceMoment_on_cell n F i tx hi]
  let d := (S.trajectory n).D i.succ
  have hLy : d.Ly=g.initial.Ly := ((S.trajectory n).profile i.succ).2.1
  have hp : Integrable (fun y => d.p (tx.2,y)) (volume.restrict (Icc 0 g.initial.Ly)) := by
    rw [← hLy]
    exact d.slice_integrable d.sp.continuous tx.2
  have hmass : (∫ y in Icc 0 g.initial.Ly, d.p (tx.2,y))=d.q tx.2 := by
    rw [← hLy]; rfl
  have hbF : ∀ᵐ y ∂volume.restrict (Icc 0 g.initial.Ly),
      |F (g.time (n+1) i.succ,(tx.2,y))| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hb _ ⟨g.time_mem (n+1) (Nat.succ_pos n) i.succ,⟨hxt,hy⟩⟩
  have hh := conditional_average_abs_bound (μ:=volume.restrict (Icc 0 g.initial.Ly))
    (fun y => d.p (tx.2,y)) (fun y => F (g.time (n+1) i.succ,(tx.2,y))) C hp
    ((hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (ae_of_all _ (fun y => (d.pp (tx.2,y)).le)) hbF (by rw [hmass]; exact d.q_pos tx.2)
  rwa [hmass] at hh

theorem sourceMoment_integrable (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (n : ℕ) :
    Integrable (S.sourceMoment n F) (activePriceMeasure g.T g.initial.Lx) := by
  have hi := g.continuous_sampled_product_integrable F hF (n+1) (Nat.succ_pos n)
    n (diagonalPenalty n) (S.trajectory n)
  have hnum := ((measurePreserving_prodAssoc volume (volume.restrict (Icc 0 g.initial.Lx))
    (volume.restrict (Icc 0 g.initial.Ly))).integrable_comp_of_integrable hi).integral_prod_left
  have hq := g.sampledMarginal_integrable (n+1) (Nat.succ_pos n) n
    (diagonalPenalty n) (S.trajectory n)
  have hm : AEStronglyMeasurable (S.sourceMoment n F) (activePriceMeasure g.T g.initial.Lx) :=
    ae_real_div
      (hnum.mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))).aestronglyMeasurable
      (hq.mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))).aestronglyMeasurable
  obtain ⟨C,_,hb⟩ := S.sourceMoment_uniform_bound F hF
  exact (integrable_const C).mono' hm (by simpa only [Real.norm_eq_abs] using hb n)

/-- The variance lower bound here is DERIVED on the smooth compact torus.
It is not asserted uniformly for expanding tori or original coefficients. -/
theorem sourceMoment_variance_positive_lower (hg : g.SmoothFactorTimeProfile) :
    ∃ lo : ℝ, 0 < lo ∧ ∀ n, ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      lo ≤ S.sourceMoment n g.timeV tx := by
  obtain ⟨C,hC,hb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly
    (fun w => (g.timeV w)⁻¹)
    (hg.V.continuous.inv₀ (fun w => ne_of_gt ((g.coeff w.1).pV w.2)))
  obtain ⟨U,_,hU⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly
    g.timeV hg.V.continuous
  let lo : ℝ := 1/(C+1)
  have hlo : 0 < lo := one_div_pos.mpr (by linarith)
  refine ⟨lo,hlo,?_⟩
  intro n
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)
  have hx : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.2 ∈ Icc 0 g.initial.Lx := Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht,hx] with tx htt hxt
  have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) tx.1 htime
  rw [S.sourceMoment_on_cell n g.timeV i tx hi]
  let d := (S.trajectory n).D i.succ
  have hLy : d.Ly=g.initial.Ly := ((S.trajectory n).profile i.succ).2.1
  have hp : Integrable (fun y => d.p (tx.2,y)) (volume.restrict (Icc 0 g.initial.Ly)) := by
    rw [← hLy]; exact d.slice_integrable d.sp.continuous tx.2
  have hmass : (∫ y in Icc 0 g.initial.Ly, d.p (tx.2,y))=d.q tx.2 := by
    rw [← hLy]; rfl
  have hbounds : ∀ᵐ y ∂volume.restrict (Icc 0 g.initial.Ly),
      lo ≤ g.timeV (g.time (n+1) i.succ,(tx.2,y)) ∧
      g.timeV (g.time (n+1) i.succ,(tx.2,y)) ≤ U := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hz : (g.time (n+1) i.succ,(tx.2,y)) ∈
        Icc 0 g.T ×ˢ (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly) :=
      ⟨g.time_mem (n+1) (Nat.succ_pos n) i.succ,⟨hxt,hy⟩⟩
    have hpos : 0 < g.timeV (g.time (n+1) i.succ,(tx.2,y)) := (g.coeff _).pV _
    have hInv : (g.timeV (g.time (n+1) i.succ,(tx.2,y)))⁻¹ ≤ C :=
      (le_abs_self _).trans (hb _ hz)
    have hmul : 1 ≤ C*g.timeV (g.time (n+1) i.succ,(tx.2,y)) :=
      by
        have hh := mul_le_mul_of_nonneg_right hInv hpos.le
        rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at hh
    refine ⟨?_,(le_abs_self _).trans (hU _ hz)⟩
    change 1/(C+1) ≤ _
    apply (div_le_iff₀ (by linarith : 0 < C+1)).mpr
    nlinarith
  have hh := conditional_average_bounds (μ:=volume.restrict (Icc 0 g.initial.Ly))
    (fun y => d.p (tx.2,y)) (fun y => g.timeV (g.time (n+1) i.succ,(tx.2,y))) lo U hp
    ((hg.V.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (ae_of_all _ (fun y => (d.pp (tx.2,y)).le)) hbounds (by rw [hmass]; exact d.q_pos tx.2)
  simpa only [hmass] using hh.1
end ClassicalSelectedFiniteDensitySequence

end
end LSV
