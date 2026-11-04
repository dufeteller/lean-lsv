import LSV.ActualDensityPositiveLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem rectangleMeasure_ae_mem (Lx Ly : ℝ) :
    ∀ᵐ z ∂rectangleMeasure Lx Ly, z ∈ Icc 0 Lx ×ˢ Icc 0 Ly := by
  unfold rectangleMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- Coefficients are evaluated at the actual right endpoints of the same
cells as the density; no independent approximating sequence is supplied. -/
def gridSampledProduct (s : g.FiniteFourierTrajectory m κ)
    (F : ℝ × (ℝ × ℝ) → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => F (((i.val:ℝ)+1)*g.tau,z)*(s.D i.succ).p z) t

theorem gridSampledProduct_measurable (s : g.FiniteFourierTrajectory m κ)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Measurable (fun w : ℝ × (ℝ × ℝ) => s.gridSampledProduct F w.1 w.2) :=
  finiteCellStep_parameter_measurable g.tau _ (fun i =>
    ((hF.comp (continuous_const.prodMk continuous_id)).mul (s.D i.succ).sp.continuous).measurable)

/-- A cellwise coefficient modulus gives a genuine L1 sampling error,
including integrability, without a bound on the joint density. -/
theorem gridSampledProduct_error (s : g.FiniteFourierTrajectory m κ)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (ε : ℝ) (hε : 0 ≤ ε)
    (hmod : ∀ i : Fin N, ∀ t ∈ gridTimeCell g.tau i, ∀ z ∈ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly,
      |F (((i.val:ℝ)+1)*g.tau,z)-F (t,z)| ≤ ε) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridSampledProduct F w.1 w.2-F w*s.gridDensity w.1 w.2)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    (∫ w : ℝ × (ℝ × ℝ), |s.gridSampledProduct F w.1 w.2-F w*s.gridDensity w.1 w.2|
      ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε*((N:ℝ)*g.tau) := by
  let E := fun w : ℝ × (ℝ × ℝ) => s.gridSampledProduct F w.1 w.2-F w*s.gridDensity w.1 w.2
  have hm : Measurable E := (s.gridSampledProduct_measurable F hF).sub (hF.measurable.mul s.gridDensity_measurable)
  have hz : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      w.2 ∈ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly :=
    Measure.quasiMeasurePreserving_snd.ae (rectangleMeasure_ae_mem g.initial.Lx g.initial.Ly)
  have hb : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      |E w| ≤ ε*s.gridDensity w.1 w.2 := by
    filter_upwards [hz] with w hw
    by_cases ht : w.1 ∈ Ioc 0 ((N:ℝ)*g.tau)
    · obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau w.1 ht
      have hs := finiteCellStep_on_cell g.tau g.positive_tau
        (fun i => F (((i.val:ℝ)+1)*g.tau,w.2)*(s.D i.succ).p w.2) i w.1 hi
      have hp := congrFun (s.gridDensity_on_cell i w.1 hi) w.2
      dsimp [E,gridSampledProduct]
      rw [hs,hp,← sub_mul,abs_mul,abs_of_pos ((s.D i.succ).pp w.2)]
      exact mul_le_mul_of_nonneg_right (hmod i w.1 hi w.2 hw) ((s.D i.succ).pp w.2).le
    · dsimp [E,gridSampledProduct]
      rw [finiteCellStep_outside g.tau g.positive_tau.le _ w.1 ht,s.gridDensity_outside w.1 ht]
      simp
  have hdom := s.gridDensity_space_time_integrable.const_mul ε
  have hi : Integrable E ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
    hdom.mono' hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi.abs hdom hb
  rw [integral_const_mul] at hh
  have hmass : (∫ w, s.gridDensity w.1 w.2 ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=(N:ℝ)*g.tau :=
    s.gridDensity_space_time_integral
  rwa [hmass] at hh
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
