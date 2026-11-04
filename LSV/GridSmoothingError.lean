import LSV.PeriodicSmoothingError

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The actual time-cell density is approximated by convolution with an
explicit positive normalized kernel. No compactness is assumed. -/
theorem grid_smoothing_error (s : g.FiniteFourierTrajectory m κ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun w : ℝ × (ℝ × ℝ) =>
      periodicSpatialConvolution g.initial.Lx g.initial.Ly
        (periodicProductKernel g.initial.Lx g.initial.Ly r) (s.gridDensity w.1) w.2-
      s.gridDensity w.1 w.2) (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    (∫ w : ℝ × (ℝ × ℝ),
      |periodicSpatialConvolution g.initial.Lx g.initial.Ly
        (periodicProductKernel g.initial.Lx g.initial.Ly r) (s.gridDensity w.1) w.2-
      s.gridDensity w.1 w.2| ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤
      2*r*(∑ i : Fin N, g.tau*(s.D i.succ).gradientL1) := by
  let K := periodicProductKernel g.initial.Lx g.initial.Ly r
  let F := fun p z => periodicSpatialConvolution g.initial.Lx g.initial.Ly K p z-p z
  have hF0 : F (fun _ => 0)=(fun _ => 0) := by
    funext z
    simp [F,periodicSpatialConvolution_zero]
  have hF : ∀ p, Continuous p → Continuous (F p) := fun p hp =>
    (periodicSpatialConvolution_continuous _ _ K p (periodicProductKernel_continuous _ _ _) hp).sub hp
  refine ⟨s.gridDensity_sliceOperator_integrable F hF0 hF,?_⟩
  change (∫ w : ℝ × (ℝ × ℝ), |F (s.gridDensity w.1) w.2|
    ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ _
  rw [s.gridDensity_sliceOperator_L1 F hF0 hF,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := (s.D i.succ).periodic_smoothing_error r hr
  have he := s.profile i.succ
  have hLx : (s.D i.succ).Lx=g.initial.Lx := he.1
  have hLy : (s.D i.succ).Ly=g.initial.Ly := he.2.1
  rw [hLx,hLy] at hh
  dsimp [F,K]
  nlinarith [mul_le_mul_of_nonneg_left hh g.positive_tau.le]

/-- An explicit global error bound from the existing actual Fisher budget. -/
theorem grid_smoothing_error_uniform (s : g.FiniteFourierTrajectory m κ)
    (T B r : ℝ) (hTime : (N:ℝ)*g.tau=T) (hT : 0 ≤ T) (hB : 0 ≤ B) (hr : 0 < r)
    (hF : (∑ i : Fin N, g.tau*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B) :
    (∫ w : ℝ × (ℝ × ℝ),
      |periodicSpatialConvolution g.initial.Lx g.initial.Ly
        (periodicProductKernel g.initial.Lx g.initial.Ly r) (s.gridDensity w.1) w.2-
      s.gridDensity w.1 w.2| ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤
      2*r*(T+2*B+1) := by
  have hb := s.grid_smoothing_error r hr |>.2
  have hg := s.gradient_sum_bound g.positive_tau.le B hF
  have hc := finite_weighted_time_cauchy g.tau g.positive_tau.le
    (fun i : Fin N => (s.D i.succ).gradientL1)
  rw [hTime] at hc
  have hsq : (∑ i : Fin N, g.tau*(s.D i.succ).gradientL1)^2 ≤ 2*T*B := by
    nlinarith [mul_le_mul_of_nonneg_left hg hT]
  have hbound : (∑ i : Fin N, g.tau*(s.D i.succ).gradientL1) ≤ T+2*B+1 := by
    nlinarith [sq_nonneg (T-2*B),sq_nonneg ((∑ i : Fin N, g.tau*(s.D i.succ).gradientL1)-1)]
  exact hb.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
