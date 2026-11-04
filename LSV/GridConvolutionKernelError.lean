import LSV.GridDensitySliceOperators

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- Uniform kernel approximation is now a genuine space-time L1 error
bound for the actual cellwise densities, independent of their maxima. -/
theorem grid_convolution_kernel_error (s : g.FiniteFourierTrajectory m κ)
    (K H : ℝ × ℝ → ℝ) (hK : Continuous K) (hH : Continuous H)
    (δ : ℝ) (hbound : ∀ z, |K z-H z| ≤ δ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) =>
      periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly H (s.gridDensity w.1) w.2)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    (∫ w : ℝ × (ℝ × ℝ),
      |periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly H (s.gridDensity w.1) w.2|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤
      ((N:ℝ)*g.tau)*(g.initial.Lx*g.initial.Ly*δ) := by
  let F := fun p z => periodicSpatialConvolution g.initial.Lx g.initial.Ly K p z-
    periodicSpatialConvolution g.initial.Lx g.initial.Ly H p z
  have hF0 : F (fun _ => 0)=(fun _ => 0) := by
    funext z
    simp [F,periodicSpatialConvolution_zero]
  have hF : ∀ p, Continuous p → Continuous (F p) := fun p hp =>
    (periodicSpatialConvolution_continuous _ _ K p hK hp).sub
      (periodicSpatialConvolution_continuous _ _ H p hH hp)
  refine ⟨s.gridDensity_sliceOperator_integrable F hF0 hF,?_⟩
  change (∫ w : ℝ × (ℝ × ℝ), |F (s.gridDensity w.1) w.2|
    ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ _
  rw [s.gridDensity_sliceOperator_L1 F hF0 hF]
  have hb (i : Fin N) : rectIntegral g.initial.Lx g.initial.Ly (fun x y => |F (s.D i.succ).p (x,y)|) ≤
      g.initial.Lx*g.initial.Ly*δ :=
    periodic_convolution_kernel_error_L1 _ _ g.initial.hLx.le g.initial.hLy.le K H (s.D i.succ).p
      hK hH (s.D i.succ).sp.continuous (fun z => (s.D i.succ).pp z |>.le) (s.mass i.succ) δ hbound
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hb i) g.positive_tau.le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  nlinarith
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
