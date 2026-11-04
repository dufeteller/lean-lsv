import LSV.ActualFluxProperties
import LSV.Classical.ActualFiniteFluxIdentification

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

def limitAssociatedDensity (g : ClassicalPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ)
    (w : (ℝ × ℝ) × ℝ) : ℝ := p (w.1.1,(w.1.2,w.2))
def limitAssociatedVariance (g : ClassicalPeriodicScalarCurve) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.timeV (w.1.1,(w.1.2,w.2))
def limitCalibratedFlux (g : ClassicalPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) : (ℝ × ℝ) × ℝ → ℝ :=
  Calibration.flux (ν := volume.restrict (Icc 0 g.initial.Ly)) (g.limitAssociatedDensity p) g.limitAssociatedVariance g.q
end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem associated_flux_integrable_nonnegative (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.associatedCalibratedFlux n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    (∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly, 0 ≤ S.associatedCalibratedFlux n w) := by
  let μ := activePriceMeasure g.T g.initial.Lx
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  have hP : Integrable (S.associatedDensity n) (μ.prod ν) :=
    active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (S.density_integrable n)
  have hP0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ S.associatedDensity n w :=
    ae_of_all _ (fun w => S.density_nonnegative n (w.1.1,(w.1.2,w.2)))
  have ht : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂μ.prod ν, w.1.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have hV : ∀ᵐ w ∂μ.prod ν, S.associatedDensity n w ≠ 0 → 0 < S.associatedVariance n w := by
    filter_upwards [ht] with w hw
    intro _
    apply (S.trajectory n).gridVarianceCoefficient_positive
    have he : ((n+1:ℕ):ℝ)*(g.toScalarGrid (n+1) (Nat.succ_pos n)).tau=g.T := g.total_grid_time (n+1) (Nat.succ_pos n)
    rwa [he]
  have hNum : Integrable (fun w : ℝ × (ℝ × ℝ) => (S.trajectory n).gridVarianceDensity w.1 w.2)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
    simpa only [g.trajectory_variance_sampling_identity] using
      g.continuous_sampled_product_integrable g.timeV hg.V.continuous (n+1) (Nat.succ_pos n) n
        (diagonalPenalty n) (S.trajectory n)
  have hN : Integrable (fun w => S.associatedVariance n w*S.associatedDensity n w) (μ.prod ν) := by
    have hh := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ hNum
    apply hh.congr
    exact ae_of_all _ (fun w => ((S.trajectory n).gridVarianceDensity_product _ _))
  have hm : (fun tx => ∫ y, S.associatedDensity n (tx,y) ∂ν) =ᵐ[μ] g.sampledMarginal (n+1) :=
    ae_of_all _ (fun tx => g.trajectory_factor_marginal (n+1) (Nat.succ_pos n) n (diagonalPenalty n) (S.trajectory n) tx)
  have hh := Calibration.integrable_flux_nonnegative_marginal (S.associatedDensity n) (S.associatedVariance n)
    (g.sampledMarginal (n+1)) hP hP0 hV hN hm
  exact ⟨hh.1,hh.2.2.1⟩

theorem limit_flux_integrable_nonnegative (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) :
    Integrable (g.limitCalibratedFlux p) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    (∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly, 0 ≤ g.limitCalibratedFlux p w) := by
  have hP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly p (L1.integrable_coeFn p)
  have hP0 := active_cylinder_ae g.T g.initial.Lx g.initial.Ly _ hp0
  have hV : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      g.limitAssociatedDensity p w ≠ 0 → 0 < g.limitAssociatedVariance w :=
    ae_of_all _ (fun w _ => (g.coeff w.1.1).pV (w.1.2,w.2))
  have hN := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.actual_variance_density_L1_tendsto hg f hf p hlim hsupp).1
  have hh := Calibration.integrable_flux_nonnegative_marginal (g.limitAssociatedDensity p)
    g.limitAssociatedVariance g.q hP hP0 hV hN (S.active_prescribed_marginal f hf p hlim)
  exact ⟨hh.1,hh.2.2.1⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
