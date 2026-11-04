import LSV.ActualMomentL1Limit
import LSV.Classical.ContinuousMomentPointwiseModulus

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Spatial moments of the already constructed occupation density. -/
def densityMoment (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, φ z * L.density (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly

/-- The actual jump-path moments converge in L1 to moments of the SAME
strong occupation-density limit. The endpoint zero is discarded only a.e. -/
theorem actual_moment_L1_limit (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) :
    (∀ n, Integrable ((S.trajectory (L.index n)).momentInterpolant φ) (compactTimeMeasure g.T)) ∧
    Integrable (S.densityMoment L φ) (compactTimeMeasure g.T) ∧
    Tendsto (fun n => ∫ t,
      |(S.trajectory (L.index n)).momentInterpolant φ t-S.densityMoment L φ t|
      ∂compactTimeMeasure g.T) atTop (𝓝 0) := by
  let ν := rectangleMeasure g.initial.Lx g.initial.Ly
  let fn : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun n w => φ w.2*S.density (L.index n) w
  let f : ℝ × (ℝ × ℝ) → ℝ := fun w => φ w.2*L.density w
  obtain ⟨hi,hin,hlim⟩ := continuous_cylinder_products_L1 g.T g.initial.Lx g.initial.Ly
    (fun w => φ w.2) (hφ.comp continuous_snd) (fun n => S.density (L.index n)) L.density
    (fun n => S.density_integrable (L.index n)) (L1.integrable_coeFn L.density)
    (fun n => ae_of_all _ (fun w => S.density_outside_time (L.index n) w)) L.support
    (S.density_limit_L1_integral L.index L.density L.strong)
  have hm := marginal_L1_tendsto fn f hin hi hlim
  have hf : Integrable (S.densityMoment L φ) (compactTimeMeasure g.T) := hi.integral_prod_left.restrict
  have hn n : Integrable ((S.trajectory (L.index n)).momentInterpolant φ) (compactTimeMeasure g.T) :=
    finiteJumpPath_interval_integrable g.T _ _ _
  have ha : ∀ᵐ t ∂compactTimeMeasure g.T, t ∈ Ioc 0 g.T := by
    change ∀ᵐ t ∂volume.restrict (Icc 0 g.T), t ∈ Ioc 0 g.T
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioc
  have he n : (fun t => ∫ z, fn n (t,z) ∂ν) =ᵐ[compactTimeMeasure g.T]
      (S.trajectory (L.index n)).momentInterpolant φ := by
    filter_upwards [ha] with t ht
    have htime : (((L.index n+1:ℕ):ℝ)*(g.toScalarGrid (L.index n+1) (Nat.succ_pos _)).tau)=g.T :=
      g.total_grid_time _ (Nat.succ_pos _)
    have hact : t ∈ Ioc 0 (((L.index n+1:ℕ):ℝ)*(g.toScalarGrid (L.index n+1) (Nat.succ_pos _)).tau) := by
      rwa [htime]
    have hh := (S.trajectory (L.index n)).gridDensity_moment φ t hact
    change densityTestPairing g.initial.Lx g.initial.Ly ((S.trajectory (L.index n)).gridDensity t) φ = _ at hh
    have hc : Continuous (fun z => φ z*(S.trajectory (L.index n)).gridDensity t z) :=
      hφ.mul ((S.trajectory (L.index n)).gridDensity_smooth_slice t).continuous
    change (∫ z, φ z*(S.trajectory (L.index n)).gridDensity t z ∂rectangleMeasure g.initial.Lx g.initial.Ly) = _
    calc
      _ = rectIntegral g.initial.Lx g.initial.Ly (fun x y => φ (x,y)*(S.trajectory (L.index n)).gridDensity t (x,y)) :=
        (rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly _ hc).symm
      _ = _ := by simpa only [densityTestPairing,mul_comm] using hh
  refine ⟨hn,hf,?_⟩
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) _ hm
  intro n
  have hie : Integrable (fun t => |(∫ z, fn n (t,z) ∂ν)-(∫ z, f (t,z) ∂ν)|) volume :=
    ((hin n).integral_prod_left.sub hi.integral_prod_left).abs
  have hb := integral_mono_measure (μ := compactTimeMeasure g.T) (ν := (volume : Measure ℝ)) Measure.restrict_le_self
    (ae_of_all volume (fun t => abs_nonneg ((∫ z, fn n (t,z) ∂ν)-(∫ z, f (t,z) ∂ν)))) hie
  have heq : (∫ t, |(S.trajectory (L.index n)).momentInterpolant φ t-S.densityMoment L φ t|
      ∂compactTimeMeasure g.T) =
      ∫ t, |(∫ z, fn n (t,z) ∂ν)-(∫ z, f (t,z) ∂ν)| ∂compactTimeMeasure g.T := by
    apply integral_congr_ae
    filter_upwards [he n] with t ht
    rw [ht]
    rfl
  rw [heq]
  exact hb
end ClassicalSelectedFiniteDensitySequence
end
end LSV
