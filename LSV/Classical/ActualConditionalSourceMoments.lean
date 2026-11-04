import LSV.ActualConditionalSourceMoments
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualSampledMarginalBounds
import LSV.Classical.FactorMarginalStrongLimit

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

theorem sampledMarginal_positive_price_bounds (g : ClassicalPeriodicScalarCurve) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ n, ∀ᵐ tx : ℝ × ℝ
      ∂activePriceMeasure g.T g.initial.Lx,
      lo ≤ g.sampledMarginal (n+1) tx ∧ g.sampledMarginal (n+1) tx ≤ hi := by
  obtain ⟨lo,hi,hlo,_,hb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx
    g.initial.hLx g.q g.continuous_q g.positive_q g.periodic_q
  refine ⟨lo,hi,hlo,?_⟩
  intro n
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with tx hw
  have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) tx.1 htime
  rw [sampledMarginal,finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i _ hi]
  exact hb _ (g.time_mem (n+1) (Nat.succ_pos n) i.succ) _

theorem sampledMarginal_price_ae_tendsto (g : ClassicalPeriodicScalarCurve) :
    ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      Tendsto (fun n => g.sampledMarginal (n+1) tx) atTop (𝓝 (g.q tx)) := by
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)
  have hx : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.2 ∈ Icc 0 g.initial.Lx := Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht,hx] with tx hwt hwx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := g.sampledMarginal_error_bound (ε/2) (by linarith)
  have hmesh := (ClassicalSelectedFiniteDensitySequence.time_mesh_tendsto (g:=g)).eventually (gt_mem_nhds hδ)
  filter_upwards [hmesh] with n hn
  have hh := hmod (n+1) (Nat.succ_pos n) hn.le tx hwx
  simp only [windowMarginal,timeWindow,Set.indicator_of_mem hwt,one_mul,mul_one] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt (by linarith)
end ClassicalPeriodicScalarCurve

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Actual conditional moments of ANY continuous primitive weight, along the
same selected density limit. Neither moment convergence nor a density a.e.
subsequence is an assumption. Bounds on the sampled denominator are derived
from the auxiliary scalar curve, not added to the original model. -/
theorem actual_conditional_source_moment_L1 (L : S.StrongDensityLimit)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    let μ := activePriceMeasure g.T g.initial.Lx
    let An := fun n (tx : ℝ × ℝ) => ∫ y in Icc 0 g.initial.Ly,
      (S.trajectory (L.index n)).gridSampledProduct F tx.1 (tx.2,y)
    let A := fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly,
      F (tx.1,(tx.2,y))*L.density (tx.1,(tx.2,y))
    Integrable (fun tx => A tx / g.q tx) μ ∧
      Tendsto (fun n => ∫ tx,
        |An n tx / g.sampledMarginal (L.index n+1) tx-A tx / g.q tx| ∂μ)
        atTop (𝓝 0) := by
  let μ := activePriceMeasure g.T g.initial.Lx
  let An := fun n (tx : ℝ × ℝ) => ∫ y in Icc 0 g.initial.Ly,
    (S.trajectory (L.index n)).gridSampledProduct F tx.1 (tx.2,y)
  let A := fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly,
    F (tx.1,(tx.2,y))*L.density (tx.1,(tx.2,y))
  have hh := S.sampled_products_L1_tendsto F hF L.index L.strict_index.tendsto_atTop
    L.density (L1.integrable_coeFn L.density) L.support (S.density_limit_L1_integral _ _ L.strong)
  have hni (n : ℕ) := g.continuous_sampled_product_integrable F hF
    (L.index n+1) (Nat.succ_pos _) (L.index n) (diagonalPenalty (L.index n)) (S.trajectory (L.index n))
  have hAn (n : ℕ) : Integrable (An n) μ := by
    have hi := (measurePreserving_prodAssoc volume
      (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))).integrable_comp_of_integrable (hni n)
    exact hi.integral_prod_left.mono_measure
      (Measure.prod_mono Measure.restrict_le_self (le_refl _))
  have hA : Integrable A μ := by
    have hi := (measurePreserving_prodAssoc volume
      (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))).integrable_comp_of_integrable hh.1
    exact hi.integral_prod_left.mono_measure
      (Measure.prod_mono Measure.restrict_le_self (le_refl _))
  have hconv : Tendsto (fun n => ∫ tx, |An n tx-A tx| ∂μ) atTop (𝓝 0) := by
    have hc := factor_marginal_L1_tendsto volume
      (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
      (fun n w => (S.trajectory (L.index n)).gridSampledProduct F w.1 w.2)
      (fun w => F w*L.density w) hni hh.1 hh.2
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hc
    intro n
    exact integral_mono_measure
      (Measure.prod_mono Measure.restrict_le_self (le_refl _))
      (ae_of_all _ (fun _ => abs_nonneg _))
      (((measurePreserving_prodAssoc volume
        (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))).integrable_comp_of_integrable (hni n)).integral_prod_left.sub
        ((measurePreserving_prodAssoc volume
        (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))).integrable_comp_of_integrable hh.1).integral_prod_left).abs
  obtain ⟨lo,hi,hlo,hb⟩ := g.sampledMarginal_positive_price_bounds
  have hqn (n : ℕ) : AEStronglyMeasurable
      (fun tx => (g.sampledMarginal (L.index n+1) tx)⁻¹) μ := by
    have hq := g.sampledMarginal_integrable (L.index n+1) (Nat.succ_pos _) (L.index n)
      (diagonalPenalty (L.index n)) (S.trajectory (L.index n))
    exact (measurable_inv.comp_aemeasurable (hq.mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hq : AEStronglyMeasurable (fun tx => (g.q tx)⁻¹) μ :=
    (measurable_inv.comp g.continuous_q.measurable).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ tx ∂μ, |(g.sampledMarginal (L.index n+1) tx)⁻¹| ≤ lo⁻¹ := by
    filter_upwards [hb (L.index n)] with tx hx
    rw [abs_of_pos (inv_pos.mpr (hlo.trans_le hx.1))]
    exact inv_anti₀ hlo hx.1
  have ht : ∀ᵐ tx ∂μ, Tendsto (fun n => (g.sampledMarginal (L.index n+1) tx)⁻¹)
      atTop (𝓝 ((g.q tx)⁻¹)) := by
    have hpos : ∀ᵐ tx ∂μ, 0 < g.q tx := by
      have htime : ∀ᵐ tx : ℝ × ℝ ∂μ, tx.1 ∈ Ioc 0 g.T :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      exact htime.mono (fun tx hx => g.positive_q _ ⟨hx.1.le,hx.2⟩ _)
    filter_upwards [g.sampledMarginal_price_ae_tendsto,hpos] with tx hx hy
    exact (hx.comp L.strict_index.tendsto_atTop).inv₀ (ne_of_gt hy)
  have hw := bounded_multiplier_L1 An
    (fun n tx => (g.sampledMarginal (L.index n+1) tx)⁻¹) A
    (fun tx => (g.q tx)⁻¹) lo⁻¹ hAn hA hqn hq (inv_nonneg.mpr hlo.le) hbound ht hconv
  simpa only [div_eq_mul_inv,mul_comm] using hw
end ClassicalSelectedFiniteDensitySequence

end
end LSV
