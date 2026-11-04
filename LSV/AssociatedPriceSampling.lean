import LSV.AssociatedCoefficientSampling

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarCurve

def associatedAveragedPrice (g : SmoothPeriodicScalarCurve) (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) =>
    (g.averagedCoeff (n+1) (Nat.succ_pos n) i).a w.1.2) w.1.1

theorem associatedAveragedPrice_measurable (g : SmoothPeriodicScalarCurve) (n : ℕ) :
    Measurable (g.associatedAveragedPrice n) := by
  have hm := finiteCellStep_parameter_measurable (g.tau (n+1))
    (fun i : Fin (n+1) => fun z : ℝ × ℝ => (g.averagedCoeff (n+1) (Nat.succ_pos n) i).a z.1)
    (fun i => ((g.averagedCoeff (n+1) (Nat.succ_pos n) i).sa.continuous.comp continuous_fst).measurable)
  exact hm.comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).prodMk measurable_snd))

/-- The actual time-averaged price coefficient is uniformly bounded on all
grids and converges to a(t,x), including its distinct averaging correction. -/
theorem associatedAveragedPrice_bounds_tendsto (g : SmoothPeriodicScalarCurve) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly, |g.associatedAveragedPrice n w| ≤ C) ∧
      (∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
        Tendsto (fun n => g.associatedAveragedPrice n w) atTop (𝓝 (g.a w.1))) := by
  obtain ⟨c,C,hc,hC,hbound⟩ := g.grid_price_uniform_ellipticity
  let F := fun w : ℝ × (ℝ × ℝ) => g.a (w.1,w.2.1)
  have hF : Continuous F := g.smooth_a.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  obtain ⟨_,_,_,hSample⟩ := g.associatedSampledField_bounds_tendsto F hF
  refine ⟨C,hC.le,?_,?_⟩
  · intro n
    filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw
    have ht : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact hw.1
    obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 ht
    unfold associatedAveragedPrice
    rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi]
    rw [abs_of_pos ((g.averagedCoeff (n+1) (Nat.succ_pos n) i).pa w.1.2)]
    exact (hbound (n+1) (Nat.succ_pos n) i w.1.2).2
  · filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly,hSample] with w hw hs
    have hDiff : Tendsto (fun n => g.associatedAveragedPrice n w-g.associatedSampledField n F w) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [g.grid_price_consistency_eventually ε hε] with n hn
      have ht : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
        rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact hw.1
      obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 ht
      unfold associatedAveragedPrice associatedSampledField sampledField
      simp_rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi]
      simpa only [F,Real.dist_eq,sub_zero] using hn i w.1.2
    have hh := hDiff.add hs
    have he : (fun n => (g.associatedAveragedPrice n w-g.associatedSampledField n F w)+g.associatedSampledField n F w)=
        (fun n => g.associatedAveragedPrice n w) := by funext n; ring
    simpa only [he,F,zero_add] using hh

/-- The square-root price multipliers inherit the proved bound and limit;
no lower bound for a conditional expectation is invoked. -/
theorem associatedPriceRoot_bounds_tendsto (g : SmoothPeriodicScalarCurve) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly, |Real.sqrt (g.associatedAveragedPrice n w)| ≤ C) ∧
      (∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
        Tendsto (fun n => Real.sqrt (g.associatedAveragedPrice n w)) atTop (𝓝 (Real.sqrt (g.a w.1)))) := by
  obtain ⟨C,hC,hbound,ht⟩ := g.associatedAveragedPrice_bounds_tendsto
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_,?_⟩
  · intro n
    exact (hbound n).mono (fun w hw => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans hw))
  · exact ht.mono (fun w hw => (Real.continuous_sqrt.tendsto _).comp hw)
end SmoothPeriodicScalarCurve
end
end LSV
