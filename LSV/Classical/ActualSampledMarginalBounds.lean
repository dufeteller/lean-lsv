import LSV.ActualSampledMarginalBounds
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.SelectedDensitySquareBudget

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Scalar positivity on the compact smooth approximation supplies the
sampled marginal's positive bounds, uniformly in the actual grid index. -/
theorem sampledMarginal_positive_active_bounds (g : ClassicalPeriodicScalarCurve) :
    ∃ lo hi : ℝ, 0<lo ∧ ∀ n, ∀ᵐ w : (ℝ × ℝ) × ℝ
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      lo≤g.sampledMarginal (n+1) w.1 ∧ g.sampledMarginal (n+1) w.1≤hi := by
  obtain ⟨lo,hi,hlo,hhi,hb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx
    g.initial.hLx g.q g.continuous_q g.positive_q g.periodic_q
  refine ⟨lo,hi,hlo,?_⟩
  intro n
  have ht : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      w.1.1∈Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  filter_upwards [ht] with w hw
  have htime : w.1.1∈Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 htime
  rw [sampledMarginal,finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i _ hi]
  exact hb _ (g.time_mem (n+1) (Nat.succ_pos n) i.succ) _

/-- Pointwise convergence of the actual scalar samples follows from the
proved uniform cell modulus and the actual time mesh, not a supplied limit. -/
theorem sampledMarginal_active_ae_tendsto (g : ClassicalPeriodicScalarCurve) :
    ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      Tendsto (fun n => g.sampledMarginal (n+1) w.1) atTop (𝓝 (g.q w.1)) := by
  have ht : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      w.1.1∈Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have hx : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      w.1.2∈Icc 0 g.initial.Lx := Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [ht,hx] with w hwt hwx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := g.sampledMarginal_error_bound (ε/2) (by linarith)
  have hmesh := (ClassicalSelectedFiniteDensitySequence.time_mesh_tendsto (g:=g)).eventually (gt_mem_nhds hδ)
  filter_upwards [hmesh] with n hn
  have hh := hmod (n+1) (Nat.succ_pos n) hn.le w.1 hwx
  simp only [windowMarginal,timeWindow,Set.indicator_of_mem hwt,one_mul,mul_one] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt (by linarith)
end ClassicalPeriodicScalarCurve

end
end LSV
