import LSV.SelectedFiniteDensitySequence

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integral distances agree with the actual L1 metric; this is used when
extracting a strong subsequence, not a weaker distributional topology. -/
theorem actual_toL1_distance {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f h : α → ℝ) (hf : Integrable f μ) (hh : Integrable h μ) :
    dist (hf.toL1 f) (hh.toL1 h)=(∫ w, |f w-h w| ∂μ) := by
  rw [dist_eq_norm,← MeasureTheory.Integrable.toL1_sub f h hf hh]
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using L1.norm_of_fun_eq_integral_norm (hf.sub hh)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def densityL1 (n : ℕ) : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
  (S.density_integrable n).toL1 (S.density n)

theorem densityL1_norm (n : ℕ) : ‖S.densityL1 n‖=g.T := by
  have hh := L1.norm_of_fun_eq_integral_norm (S.density_integrable n)
  change ‖S.densityL1 n‖=_ at hh
  simpa only [Real.norm_eq_abs,S.density_L1 n] using hh

theorem densityL1_distance (n k : ℕ) :
    dist (S.densityL1 n) (S.densityL1 k)=
      (∫ w, |S.density n w-S.density k w|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) :=
  actual_toL1_distance _ _ _ (S.density_integrable n) (S.density_integrable k)

theorem density_nonnegative (n : ℕ) (w : ℝ × (ℝ × ℝ)) : 0 ≤ S.density n w :=
  (S.trajectory n).gridDensity_nonnegative w.1 w.2

theorem density_outside_time (n : ℕ) (w : ℝ × (ℝ × ℝ)) (hw : w.1 ∉ Ioc 0 g.T) :
    S.density n w=0 := by
  have ht : ((n+1:ℕ):ℝ)*(g.toScalarGrid (n+1) (Nat.succ_pos n)).tau=g.T :=
    g.total_grid_time (n+1) (Nat.succ_pos n)
  have hh := (S.trajectory n).gridDensity_outside w.1 (by rwa [ht])
  exact congrFun hh w.2

/-- The same selected sequence carries the uniform spatial translation
bound used together with its temporal modulus in strong compactness. -/
theorem density_spatial_translation (n : ℕ) (h : ℝ × ℝ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => |S.density n (w.1,w.2+h)-S.density n w|)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    (∫ w : ℝ × (ℝ × ℝ), |S.density n (w.1,w.2+h)-S.density n w|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))^2 ≤
      2*g.T*S.B*(‖(h.1 : AddCircle g.initial.Lx)‖+‖(h.2 : AddCircle g.initial.Ly)‖)^2 := by
  refine ⟨(S.trajectory n).gridSpatialDifference_abs_integrable h,?_⟩
  exact (S.trajectory n).gridDensity_spatial_translation_torus_bound g.T S.B
    (g.total_grid_time (n+1) (Nat.succ_pos n)) (S.fisher_budget n) h
end SelectedFiniteDensitySequence
end
end LSV
