import LSV.ActualCalibratedFluxLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The actual calibrated density entering the finite forward equation. -/
def gridCalibratedDensity (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).w z*(s.D i.succ).p z) t
end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The quotient assembled from conditional moments agrees with the true
finite flux, not just with a separate nonlinear functional of the sequence. -/
theorem associated_flux_equals_finite_flux (n : ℕ) (w : (ℝ × ℝ) × ℝ)
    (ht : w.1.1 ∈ Ioc 0 g.T) :
    S.associatedCalibratedFlux n w=(S.trajectory n).gridCalibratedDensity w.1.1 (w.1.2,w.2) := by
  let s := S.trajectory n
  have htime : ((n+1:ℕ):ℝ)*(g.toScalarGrid (n+1) (Nat.succ_pos n)).tau=g.T := g.total_grid_time (n+1) (Nat.succ_pos n)
  have ht' : w.1.1 ∈ Ioc 0 ((n+1:ℕ)* (g.toScalarGrid (n+1) (Nat.succ_pos n)).tau) := by rwa [htime]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.toScalarGrid (n+1) (Nat.succ_pos n)).tau w.1.1 ht'
  have hD : ∀ y : ℝ, S.associatedDensity n (w.1,y)=(s.D i.succ).p (w.1.2,y) := by
    intro y
    exact congrFun (s.gridDensity_on_cell i w.1.1 hi) (w.1.2,y)
  have hV : ∀ y : ℝ, S.associatedVariance n (w.1,y)=(s.D i.succ).V (w.1.2,y) := by
    intro y
    exact finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi
  have hQ : g.sampledMarginal (n+1) w.1=(s.D i.succ).q w.1.2 := by
    have hh := g.trajectory_factor_marginal (n+1) (Nat.succ_pos n) n (diagonalPenalty n) s w.1
    rw [s.gridDensity_on_cell i w.1.1 hi] at hh
    have hLy : (s.D i.succ).Ly=g.initial.Ly := (s.profile i.succ).2.1
    change (∫ y in Icc 0 g.initial.Ly, (s.D i.succ).p (w.1.2,y))= _ at hh
    rw [← hLy] at hh
    exact hh.symm
  have hLy : (s.D i.succ).Ly=g.initial.Ly := (s.profile i.succ).2.1
  unfold associatedCalibratedFlux Calibration.flux Calibration.conditionalMoment Calibration.moment
  simp_rw [hD,hV]
  rw [hQ,← hLy]
  change (s.D i.succ).V (w.1.2,w.2)*(s.D i.succ).p (w.1.2,w.2)/(s.D i.succ).M w.1.2=
    s.gridCalibratedDensity w.1.1 (w.1.2,w.2)
  unfold PeriodicScalarGrid.FiniteFourierTrajectory.gridCalibratedDensity
  rw [finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi]
  unfold TorusLSVData.w
  ring

/-- Strong convergence applies to the calibrated flux appearing in the
finite equations themselves, on the same density subsequence. -/
theorem finite_calibrated_density_L1_tendsto (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) :
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ,
      |(S.trajectory (f n)).gridCalibratedDensity w.1.1 (w.1.2,w.2)-
        Calibration.flux (ν := volume.restrict (Icc 0 g.initial.Ly))
          (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2)))
          (fun w : (ℝ × ℝ) × ℝ => g.timeV (w.1.1,(w.1.2,w.2))) g.q w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  have hh := S.actual_calibrated_flux_L1_tendsto hg f hf p hlim hp0 hsupp
  have ht : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      w.1.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have he (n : ℕ) : (∫ w : (ℝ × ℝ) × ℝ,
      |(S.trajectory (f n)).gridCalibratedDensity w.1.1 (w.1.2,w.2)-
        Calibration.flux (ν := volume.restrict (Icc 0 g.initial.Ly))
          (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2)))
          (fun w : (ℝ × ℝ) × ℝ => g.timeV (w.1.1,(w.1.2,w.2))) g.q w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)=
      (∫ w : (ℝ × ℝ) × ℝ, |S.associatedCalibratedFlux (f n) w-
        Calibration.flux (ν := volume.restrict (Icc 0 g.initial.Ly))
          (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2)))
          (fun w : (ℝ × ℝ) × ℝ => g.timeV (w.1.1,(w.1.2,w.2))) g.q w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    apply integral_congr_ae
    filter_upwards [ht] with w hw
    rw [S.associated_flux_equals_finite_flux (f n) w hw]
  simpa only [he] using hh
/-- The density, prescribed marginal and actual finite calibrated flux
limits are obtained together from a genuine common extraction. -/
theorem exists_common_actual_calibrated_limit (hg : g.SmoothFactorTimeProfile) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      Tendsto (S.densityL1 ∘ f) atTop (𝓝 p) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w) ∧
      ((fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure g.T g.initial.Lx] g.q) ∧
      Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ,
        |(S.trajectory (f n)).gridCalibratedDensity w.1.1 (w.1.2,w.2)-
          Calibration.flux (ν := volume.restrict (Icc 0 g.initial.Ly))
            (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2)))
            (fun w : (ℝ × ℝ) × ℝ => g.timeV (w.1.1,(w.1.2,w.2))) g.q w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨f,hf,p,hlim,_,_,hpos,hsupp,_⟩ := S.density_positive_strong_ae_subsequence hg
  exact ⟨f,hf,p,hlim,hpos,S.active_prescribed_marginal f hf p hlim,
    S.finite_calibrated_density_L1_tendsto hg f hf p hlim hpos hsupp⟩
end SelectedFiniteDensitySequence
end
end LSV
