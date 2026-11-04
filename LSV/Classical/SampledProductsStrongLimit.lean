import LSV.SampledProductsStrongLimit
import LSV.Classical.ContinuousCoefficientSampling

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Integrability of the sampling error is also proved on coarse grids;
only its convergence requires the mesh to be small. -/
theorem continuous_sampling_error_integrable (g : ClassicalPeriodicScalarCurve)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (N : ℕ) (hN : 0 < N) m κ
    (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridSampledProduct F w.1 w.2-F w*s.gridDensity w.1 w.2)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  obtain ⟨K,hK,hbound⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  apply (s.gridSampledProduct_error F hF (2*K) (by positivity) ?_).1
  intro i t ht z hz
  have hend : ((i.val:ℝ)+1)*g.tau N=g.time N i.succ := by
    simp only [time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  have htime : t ∈ Icc 0 g.T := by
    have hh := gridTimeCell_subset (g.tau N) (g.tau_positive N hN).le i ht
    rw [g.total_grid_time N hN] at hh
    exact ⟨hh.1.le,hh.2⟩
  have he := hbound (((i.val:ℝ)+1)*g.tau N,z) ⟨by rw [hend]; exact g.time_mem N hN i.succ,hz⟩
  have hh := hbound (t,z) ⟨htime,hz⟩
  change |F (((i.val:ℝ)+1)*g.tau N,z)-F (t,z)| ≤ 2*K
  exact (abs_sub _ _).trans (by linarith)
end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The strong limit of sampled coefficient-density products is identified
for the SAME extracted density, with no additional subsequence assumption. -/
theorem sampled_products_L1_tendsto (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hsp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      w.1 ∉ Ioc 0 g.T → p w=0)
    (hL1 : Tendsto (fun n => ∫ w, |S.density (f n) w-p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0)) :
    Integrable (fun w => F w*p w) ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ),
      |(S.trajectory (f n)).gridSampledProduct F w.1 w.2-F w*p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  let μ : Measure (ℝ × (ℝ × ℝ)) := (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)
  have hs (n : ℕ) : ∀ᵐ w ∂μ, w.1 ∉ Ioc 0 g.T → S.density (f n) w=0 :=
    ae_of_all _ (fun w ht => S.density_outside_time (f n) w ht)
  obtain ⟨hPi,hPni,hPconv⟩ := continuous_cylinder_products_L1 g.T g.initial.Lx g.initial.Ly F hF
    (fun n => S.density (f n)) p (fun n => S.density_integrable (f n)) hp hs hsp hL1
  refine ⟨hPi,?_⟩
  let A := fun n (w : ℝ × (ℝ × ℝ)) => (S.trajectory (f n)).gridSampledProduct F w.1 w.2
  let Q := fun n (w : ℝ × (ℝ × ℝ)) => F w*S.density (f n) w
  let P := fun w : ℝ × (ℝ × ℝ) => F w*p w
  have hEi (n : ℕ) : Integrable (fun w => A n w-Q n w) μ :=
    g.continuous_sampling_error_integrable F hF (f n+1) (Nat.succ_pos (f n))
      (f n) (diagonalPenalty (f n)) (S.trajectory (f n))
  have hWi (n : ℕ) : Integrable (fun w => Q n w-P w) μ := (hPni n).sub hPi
  have hAll (n : ℕ) : Integrable (fun w => A n w-P w) μ := by
    apply ((hEi n).add (hWi n)).congr
    exact ae_of_all _ (fun w => by change (A n w-Q n w)+(Q n w-P w)=_; ring)
  have hb (n : ℕ) : (∫ w, |A n w-P w| ∂μ) ≤
      (∫ w, |A n w-Q n w| ∂μ)+(∫ w, |Q n w-P w| ∂μ) := by
    have hsum : Integrable (fun w => |A n w-Q n w|+|Q n w-P w|) μ := (hEi n).abs.add (hWi n).abs
    have hh := integral_mono (hAll n).abs hsum (fun w => abs_sub_le (A n w) (Q n w) (P w))
    rwa [integral_add (hEi n).abs (hWi n).abs] at hh
  have hEconv := (S.coefficient_sampling_error_tendsto F hF).comp hf
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) hb
  simpa only [A,Q,P,μ,Function.comp_apply,add_zero] using hEconv.add hPconv
end ClassicalSelectedFiniteDensitySequence
end
end LSV
