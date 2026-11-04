import LSV.ActualTemporalResidualLimit
import LSV.ActualGeneratorKernelLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fubini with the actual active-time measure and ordinary rectangular
Lebesgue measure. Reassociation and integrability are explicit. -/
theorem active_joint_integral_as_time_rectangle (T Lx Ly : ℝ)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ∀ t, Continuous (fun z => F (t,z)))
    (hi : Integrable (fun w : (ℝ × ℝ) × ℝ => F (w.1.1,(w.1.2,w.2)))
      (activeJointMeasure T Lx Ly)) :
    (∫ w : (ℝ × ℝ) × ℝ, F (w.1.1,(w.1.2,w.2)) ∂activeJointMeasure T Lx Ly) =
      ∫ t in Ioc 0 T, rectIntegral Lx Ly (fun x y => F (t,(x,y))) := by
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hi' : Integrable F ((activeTimeMeasure T).prod (rectangleMeasure Lx Ly)) :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi
  have he := hm.integral_comp' F
  change (∫ w : (ℝ × ℝ) × ℝ, F (w.1.1,(w.1.2,w.2)) ∂activeJointMeasure T Lx Ly) =
    (∫ w, F w ∂(activeTimeMeasure T).prod (rectangleMeasure Lx Ly)) at he
  rw [he, integral_prod _ hi']
  apply integral_congr_ae
  exact ae_of_all _ (fun t => (rectIntegral_eq_product_integral Lx Ly _ (hF t)).symm)

/-- Zero extensions really remove the complement of the time interval;
no boundary mass or unspecified endpoint value is introduced. -/
theorem time_integral_restrict_eq_full (T : ℝ) (f : ℝ → ℝ)
    (hs : ∀ t, t ∉ Ioc 0 T → f t = 0) :
    (∫ t in Ioc 0 T, f t) = ∫ t, f t := by
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    by_cases ht : t ∈ Ioc 0 T
    · simp [ht]
    · simp [ht,hs t ht])

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The spatial integral of the genuine weak kernel is the genuine
piecewise generator moment, using periodic integration by parts in each cell. -/
theorem gridWeakGeneratorKernel_moment (s : g.FiniteFourierTrajectory m κ)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly) (t : ℝ) :
    rectIntegral g.initial.Lx g.initial.Ly (fun x y => s.gridWeakGeneratorKernel φ t (x,y)) =
      finiteCellStep g.tau (fun i => rectIntegral g.initial.Lx g.initial.Ly
        (fun x y => φ (x,y)*(s.D i.succ).operator (x,y))) t := by
  by_cases ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
    simp only [gridWeakGeneratorKernel]
    simp_rw [finiteCellStep_on_cell g.tau g.positive_tau _ i t hi]
    have hp : PeriodicXY φ (s.D i.succ).Lx (s.D i.succ).Ly := by
      rw [(s.profile i.succ).1,(s.profile i.succ).2.1]
      exact hpφ
    have hh := (s.D i.succ).operator_test_pairing φ hφ hp
    rw [(s.profile i.succ).1,(s.profile i.succ).2.1] at hh
    exact hh.symm
  · simp only [gridWeakGeneratorKernel]
    simp_rw [finiteCellStep_outside g.tau g.positive_tau.le _ t ht]
    simp [rectIntegral]

theorem gridWeakGeneratorKernel_continuous_slice (s : g.FiniteFourierTrajectory m κ)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    Continuous (s.gridWeakGeneratorKernel φ t) := by
  by_cases ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
    have he : s.gridWeakGeneratorKernel φ t = (s.D i.succ).weakTestKernel φ := by
      funext z
      exact finiteCellStep_on_cell g.tau g.positive_tau _ i t hi
    rw [he]
    exact ((s.D i.succ).smooth_weakTestKernel φ hφ).continuous
  · have he : s.gridWeakGeneratorKernel φ t = fun _ => 0 := by
      funext z
      exact finiteCellStep_outside g.tau g.positive_tau.le _ t ht
    rw [he]
    exact continuous_const
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
