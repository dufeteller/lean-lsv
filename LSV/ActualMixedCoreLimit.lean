import LSV.ActualFluxProperties

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarCurve

def limitMixedCore (g : SmoothPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  Real.sqrt (g.limitCalibratedFlux p w)*Real.sqrt (g.limitAssociatedDensity p w)
end SmoothPeriodicScalarCurve
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

def gridMixedCore (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => Real.sqrt ((s.D i.succ).w z)*(s.D i.succ).p z) t
end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def associatedMixedCore (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  Real.sqrt (S.associatedCalibratedFlux n w)*Real.sqrt (S.associatedDensity n w)

/-- The Hellinger product is identified with the mixed core of the actual
finite density, including the density factor p rather than sqrt p. -/
theorem associated_mixed_core_equals_finite (n : ℕ) (w : (ℝ × ℝ) × ℝ)
    (ht : w.1.1 ∈ Ioc 0 g.T) :
    S.associatedMixedCore n w=(S.trajectory n).gridMixedCore w.1.1 (w.1.2,w.2) := by
  let s := S.trajectory n
  have htime : ((n+1:ℕ):ℝ)*(g.toScalarGrid (n+1) (Nat.succ_pos n)).tau=g.T := g.total_grid_time (n+1) (Nat.succ_pos n)
  have ht' : w.1.1 ∈ Ioc 0 ((n+1:ℕ)* (g.toScalarGrid (n+1) (Nat.succ_pos n)).tau) := by rwa [htime]
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.toScalarGrid (n+1) (Nat.succ_pos n)).tau w.1.1 ht'
  unfold associatedMixedCore
  rw [S.associated_flux_equals_finite_flux n w ht]
  have hp : S.associatedDensity n w=(s.D i.succ).p (w.1.2,w.2) :=
    congrFun (s.gridDensity_on_cell i w.1.1 hi) (w.1.2,w.2)
  rw [hp]
  unfold PeriodicScalarGrid.FiniteFourierTrajectory.gridCalibratedDensity
    PeriodicScalarGrid.FiniteFourierTrajectory.gridMixedCore
  simp_rw [finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi]
  rw [Real.sqrt_mul ((s.D i.succ).w_pos _).le,mul_assoc,Real.mul_self_sqrt ((s.D i.succ).pp _).le]

/-- Both integrability and strong convergence of the true root-product
follow from the constructed density and calibrated-flux limits. -/
theorem associated_mixed_core_L1_tendsto (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) :
    Integrable (g.limitMixedCore p) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    (∀ n, Integrable (S.associatedMixedCore (f n)) (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) ∧
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ, |S.associatedMixedCore (f n) w-g.limitMixedCore p w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  have hF := S.limit_flux_integrable_nonnegative hg f hf p hlim hp0 hsupp
  have hFn := fun n => S.associated_flux_integrable_nonnegative hg (f n)
  have hP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly p (L1.integrable_coeFn p)
  have hPn := fun n => active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (S.density_integrable (f n))
  have hP0 := active_cylinder_ae g.T g.initial.Lx g.initial.Ly _ hp0
  have hPn0 (n : ℕ) : ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly, 0 ≤ S.associatedDensity (f n) w :=
    ae_of_all _ (fun w => S.density_nonnegative (f n) (w.1.1,(w.1.2,w.2)))
  have hPL1 := active_cylinder_L1_tendsto g.T g.initial.Lx g.initial.Ly (fun n => S.density (f n)) p
    (fun n => S.density_integrable (f n)) (L1.integrable_coeFn p) (S.density_limit_L1_integral f p hlim)
  exact sqrt_product_L1_tendsto (fun n => S.associatedCalibratedFlux (f n)) (fun n => S.associatedDensity (f n))
    (g.limitCalibratedFlux p) (g.limitAssociatedDensity p) (fun n => (hFn n).1) hPn hF.1 hP
    (fun n => (hFn n).2) hPn0 hF.2 hP0 (S.actual_calibrated_flux_L1_tendsto hg f hf p hlim hp0 hsupp) hPL1
end SelectedFiniteDensitySequence
end
end LSV
