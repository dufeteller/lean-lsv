import LSV.ActualCalibratedFluxLimit
import LSV.Classical.ActiveCylinderLimits

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def associatedDensity (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ := S.density n (w.1.1,(w.1.2,w.2))
def associatedVariance (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  (S.trajectory n).gridVarianceCoefficient w.1.1 (w.1.2,w.2)

def associatedCalibratedFlux (n : ℕ) : (ℝ × ℝ) × ℝ → ℝ :=
  Calibration.flux (ν := volume.restrict (Icc 0 g.initial.Ly))
    (S.associatedDensity n) (S.associatedVariance n) (g.sampledMarginal (n+1))

/-- The actual conditional quotient converges strongly for the SAME strong
density limit. All linear-product convergence and the marginal identity
are discharged from the constructed finite solutions. -/
theorem actual_calibrated_flux_L1_tendsto (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      w.1 ∉ Ioc 0 g.T → p w=0) :
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ,
      |S.associatedCalibratedFlux (f n) w-
        Calibration.flux (ν := volume.restrict (Icc 0 g.initial.Ly))
          (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2)))
          (fun w : (ℝ × ℝ) × ℝ => g.timeV (w.1.1,(w.1.2,w.2))) g.q w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  let μ := activePriceMeasure g.T g.initial.Lx
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  let Pn := fun n => S.associatedDensity (f n)
  let Vn := fun n => S.associatedVariance (f n)
  let P := fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2))
  let V := fun w : (ℝ × ℝ) × ℝ => g.timeV (w.1.1,(w.1.2,w.2))
  let Qn := fun n => g.sampledMarginal (f n+1)
  have hPn (n : ℕ) : Integrable (Pn n) (μ.prod ν) :=
    active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (S.density_integrable (f n))
  have hP : Integrable P (μ.prod ν) := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly p (L1.integrable_coeFn p)
  have hPn0 (n : ℕ) : ∀ᵐ w ∂μ.prod ν, 0 ≤ Pn n w :=
    ae_of_all _ (fun w => S.density_nonnegative (f n) (w.1.1,(w.1.2,w.2)))
  have hP0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ P w := active_cylinder_ae g.T g.initial.Lx g.initial.Ly _ hp0
  have ht : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂μ.prod ν, w.1.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have hVn (n : ℕ) : ∀ᵐ w ∂μ.prod ν, Pn n w ≠ 0 → 0 < Vn n w := by
    filter_upwards [ht] with w hw
    intro _
    apply (S.trajectory (f n)).gridVarianceCoefficient_positive
    have he : ((f n+1:ℕ):ℝ)*(g.toScalarGrid (f n+1) (Nat.succ_pos (f n))).tau=g.T :=
      g.total_grid_time (f n+1) (Nat.succ_pos (f n))
    rwa [he]
  have hV : ∀ᵐ w ∂μ.prod ν, P w ≠ 0 → 0 < V w :=
    ae_of_all _ (fun w _ => (g.coeff w.1.1).pV (w.1.2,w.2))
  have hvar := S.actual_variance_density_L1_tendsto hg f hf p hlim hsupp
  have hNum (n : ℕ) : Integrable (fun w : ℝ × (ℝ × ℝ) =>
      (S.trajectory (f n)).gridVarianceDensity w.1 w.2)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
    simpa only [g.trajectory_variance_sampling_identity] using
      g.continuous_sampled_product_integrable g.timeV hg.V.continuous (f n+1) (Nat.succ_pos (f n))
        (f n) (diagonalPenalty (f n)) (S.trajectory (f n))
  have heNum (n : ℕ) (w : (ℝ × ℝ) × ℝ) : Vn n w*Pn n w=
      (S.trajectory (f n)).gridVarianceDensity w.1.1 (w.1.2,w.2) :=
    ((S.trajectory (f n)).gridVarianceDensity_product _ _).symm
  have hNn (n : ℕ) : Integrable (fun w => Vn n w*Pn n w) (μ.prod ν) := by
    have hh := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (hNum n)
    change Integrable (fun w : (ℝ × ℝ) × ℝ => (S.trajectory (f n)).gridVarianceDensity w.1.1 (w.1.2,w.2)) (μ.prod ν) at hh
    apply hh.congr
    exact ae_of_all _ (fun w => (heNum n w).symm)
  have hN : Integrable (fun w => V w*P w) (μ.prod ν) :=
    active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ hvar.1
  have hmN (n : ℕ) : (fun tx => ∫ y, Pn n (tx,y) ∂ν) =ᵐ[μ] Qn n :=
    ae_of_all _ (fun tx => g.trajectory_factor_marginal (f n+1) (Nat.succ_pos (f n)) (f n)
      (diagonalPenalty (f n)) (S.trajectory (f n)) tx)
  have hm : (fun tx => ∫ y, P (tx,y) ∂ν) =ᵐ[μ] g.q := S.active_prescribed_marginal f hf p hlim
  have hPL1 := active_cylinder_L1_tendsto g.T g.initial.Lx g.initial.Ly
    (fun n => S.density (f n)) p (fun n => S.density_integrable (f n)) (L1.integrable_coeFn p)
    (S.density_limit_L1_integral f p hlim)
  have hNL1 := active_cylinder_L1_tendsto g.T g.initial.Lx g.initial.Ly
    (fun n w => (S.trajectory (f n)).gridVarianceDensity w.1 w.2) (fun w => g.timeV w*p w)
    hNum hvar.1 hvar.2
  change Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ, |(S.trajectory (f n)).gridVarianceDensity w.1.1 (w.1.2,w.2)-V w*P w| ∂μ.prod ν) atTop (𝓝 0) at hNL1
  simp_rw [← heNum] at hNL1
  exact Calibration.flux_L1_tendsto Pn Vn P V Qn g.q hPn hP hPn0 hP0 hVn hV hNn hN hmN hm
    g.active_q_positive hPL1 hNL1
end ClassicalSelectedFiniteDensitySequence
end
end LSV
