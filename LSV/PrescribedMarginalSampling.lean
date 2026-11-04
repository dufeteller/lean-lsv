import LSV.FactorMarginalStrongLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem timeWindow_integrable (T : ℝ) : Integrable (timeWindow T) volume :=
  (integrableOn_const (s := Ioc 0 T) (C := (1:ℝ)) (by simp)).integrable_indicator measurableSet_Ioc

theorem time_price_window_integrable (T L : ℝ) :
    Integrable (fun w : ℝ × ℝ => timeWindow T w.1)
      ((volume : Measure ℝ).prod (volume.restrict (Icc 0 L))) := by
  have hh := (timeWindow_integrable T).mul_prod (integrable_const (μ := volume.restrict (Icc 0 L)) (1:ℝ))
  simpa only [mul_one] using hh

namespace SmoothPeriodicScalarCurve

def windowMarginal (g : SmoothPeriodicScalarCurve) (w : ℝ × ℝ) : ℝ :=
  timeWindow g.T w.1*g.q w

def sampledMarginal (g : SmoothPeriodicScalarCurve) (N : ℕ) (w : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau N) (fun i : Fin N => g.q (g.time N i.succ,w.2)) w.1

theorem trajectory_factor_marginal (g : SmoothPeriodicScalarCurve)
    (N : ℕ) (hN : 0 < N) m κ (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) (w : ℝ × ℝ) :
    (∫ y in Icc 0 g.initial.Ly, s.gridDensity w.1 (w.2,y))=g.sampledMarginal N w := by
  by_cases ht : w.1 ∈ Ioc 0 ((N:ℝ)*g.tau N)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau N) w.1 ht
    have hp := s.gridDensity_on_cell i w.1 hi
    change (∫ y in Icc 0 g.initial.Ly, s.gridDensity w.1 (w.2,y))=
      finiteCellStep (g.tau N) (fun j : Fin N => g.q (g.time N j.succ,w.2)) w.1
    rw [finiteCellStep_on_cell (g.tau N) (g.tau_positive N hN) _ i w.1 hi,hp]
    have hprof := s.profile i.succ
    have hq := congrFun hprof.2.2 w.2
    change (∫ y in Icc 0 (s.D i.succ).Ly, (s.D i.succ).p (w.2,y))=g.q (g.time N i.succ,w.2) at hq
    rwa [hprof.2.1] at hq
  · have hp := s.gridDensity_outside w.1 ht
    unfold sampledMarginal
    rw [finiteCellStep_outside (g.tau N) (g.tau_positive N hN).le _ w.1 ht,hp]
    simp

theorem sampledMarginal_integrable (g : SmoothPeriodicScalarCurve)
    (N : ℕ) (hN : 0 < N) m κ (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) :
    Integrable (g.sampledMarginal N) ((volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx))) := by
  have hi := (measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))).integrable_comp_of_integrable
    s.gridDensity_space_time_integrable
  have hm := hi.integral_prod_left
  apply hm.congr
  exact ae_of_all _ (fun w => g.trajectory_factor_marginal N hN m κ s w)

theorem windowMarginal_integrable (g : SmoothPeriodicScalarCurve) :
    Integrable g.windowMarginal ((volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx))) := by
  obtain ⟨K,hK,hbound⟩ := continuous_test_rectangle_bound g.T g.initial.Lx g.q g.smooth_q.continuous
  have hm : Measurable g.windowMarginal := by
    exact (((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul g.smooth_q.continuous.measurable)
  have hz : ∀ᵐ w : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx))),
      w.2 ∈ Icc 0 g.initial.Lx := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hb : ∀ᵐ w ∂((volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx))),
      |g.windowMarginal w| ≤ K*timeWindow g.T w.1 := by
    filter_upwards [hz] with w hw
    by_cases ht : w.1 ∈ Ioc 0 g.T
    · simpa only [windowMarginal,timeWindow,Set.indicator_of_mem ht,one_mul,mul_one] using
        hbound w ⟨⟨ht.1.le,ht.2⟩,hw⟩
    · simp [windowMarginal,timeWindow,ht]
  exact ((time_price_window_integrable g.T g.initial.Lx).const_mul K).mono' hm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)

/-- The scalar q sampled at actual right endpoints converges in the true
space-time marginal L1 norm; the time-zero extension is handled explicitly. -/
theorem sampledMarginal_error_bound (g : SmoothPeriodicScalarCurve)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N (hN : 0 < N), g.tau N ≤ δ →
      ∀ w : ℝ × ℝ, w.2 ∈ Icc 0 g.initial.Lx →
      |g.sampledMarginal N w-g.windowMarginal w| ≤ ε*timeWindow g.T w.1 := by
  let F := fun w : ℝ × (ℝ × ℝ) => g.q (w.1,w.2.1)
  have hF : Continuous F := g.smooth_q.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  obtain ⟨δ,hδ,hmod⟩ := g.continuous_coefficient_cell_modulus F hF ε hε
  refine ⟨δ,hδ,?_⟩
  intro N hN hτ w hw
  by_cases ht : w.1 ∈ Ioc 0 g.T
  · have htime : w.1 ∈ Ioc 0 ((N:ℝ)*g.tau N) := by rwa [g.total_grid_time N hN]
    obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau N) w.1 htime
    have hh := hmod N hN hτ i w.1 hi (w.2,0) ⟨hw,⟨le_rfl,g.initial.hLy.le⟩⟩
    have he : ((i.val:ℝ)+1)*g.tau N=g.time N i.succ := by
      simp only [time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    dsimp [F] at hh
    rw [he] at hh
    simpa only [sampledMarginal,finiteCellStep_on_cell (g.tau N) (g.tau_positive N hN) _ i w.1 hi,
      windowMarginal,timeWindow,Set.indicator_of_mem ht,one_mul,mul_one] using hh
  · have htime : w.1 ∉ Ioc 0 ((N:ℝ)*g.tau N) := by rwa [g.total_grid_time N hN]
    simp only [sampledMarginal,finiteCellStep_outside (g.tau N) (g.tau_positive N hN).le _ w.1 htime,
      windowMarginal,timeWindow,Set.indicator_of_notMem ht,zero_mul,sub_zero,abs_zero,mul_zero,le_refl]
end SmoothPeriodicScalarCurve
end
end LSV
