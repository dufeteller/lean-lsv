import LSV.ActualVarianceStrongLimit
import LSV.MarginalConvergence

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integration in the factor variable is an L1 contraction for the actual
(time,(price,factor)) association. Reassociation of measures is proved. -/
theorem factor_marginal_L1_contraction (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy]
    (p r : ℝ × (ℝ × ℝ) → ℝ) (hp : Integrable p (μt.prod (μx.prod μy)))
    (hr : Integrable r (μt.prod (μx.prod μy))) :
    (∫ tx : ℝ × ℝ, |(∫ y, p (tx.1,(tx.2,y)) ∂μy)-(∫ y, r (tx.1,(tx.2,y)) ∂μy)| ∂μt.prod μx) ≤
      ∫ w, |p w-r w| ∂μt.prod (μx.prod μy) := by
  have hm := measurePreserving_prodAssoc μt μx μy
  have hP := hm.integrable_comp_of_integrable hp
  have hR := hm.integrable_comp_of_integrable hr
  have hb := marginal_L1_contraction (μ := μt.prod μx) (ν := μy)
    (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2)))
    (fun w : (ℝ × ℝ) × ℝ => r (w.1.1,(w.1.2,w.2))) hP hR
  have he := hm.integral_comp' (fun w => |p w-r w|)
  change (∫ w : (ℝ × ℝ) × ℝ, |p (w.1.1,(w.1.2,w.2))-r (w.1.1,(w.1.2,w.2))|
    ∂(μt.prod μx).prod μy) = _ at he
  rw [he] at hb
  exact hb

theorem factor_marginal_L1_tendsto (μt μx μy : Measure ℝ)
    [SFinite μt] [SFinite μx] [SFinite μy]
    (pn : ℕ → ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hpn : ∀ n, Integrable (pn n) (μt.prod (μx.prod μy))) (hp : Integrable p (μt.prod (μx.prod μy)))
    (hL1 : Tendsto (fun n => ∫ w, |pn n w-p w| ∂μt.prod (μx.prod μy)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ tx : ℝ × ℝ,
      |(∫ y, pn n (tx.1,(tx.2,y)) ∂μy)-(∫ y, p (tx.1,(tx.2,y)) ∂μy)| ∂μt.prod μx) atTop (𝓝 0) :=
  squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (fun n => factor_marginal_L1_contraction μt μx μy (pn n) p (hpn n) hp) hL1

namespace SmoothPeriodicScalarCurve

theorem continuous_sampled_product_integrable (g : SmoothPeriodicScalarCurve)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (N : ℕ) (hN : 0 < N) m κ
    (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridSampledProduct F w.1 w.2)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  obtain ⟨K,hK,hbound⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  have hs : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      w.1 ∉ Ioc 0 g.T → s.gridDensity w.1 w.2=0 := by
    apply ae_of_all
    intro w ht
    have htime : (N:ℝ)*(g.toScalarGrid N hN).tau=g.T := g.total_grid_time N hN
    have hh := s.gridDensity_outside w.1 (by rwa [htime])
    exact congrFun hh w.2
  have hp := (supported_cylinder_product_bound g.T g.initial.Lx g.initial.Ly K hK F hF hbound
    (fun w => s.gridDensity w.1 w.2) s.gridDensity_space_time_integrable hs).1
  have he := g.continuous_sampling_error_integrable F hF N hN m κ s
  apply (he.add hp).congr
  exact ae_of_all _ (fun w => by
    change (s.gridSampledProduct F w.1 w.2-F w*s.gridDensity w.1 w.2)+F w*s.gridDensity w.1 w.2=_
    ring)
end SmoothPeriodicScalarCurve
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Both linear moments required by the conditional quotient are identified
strongly on the SAME actual density subsequence. The prescribed-marginal
identification and the quotient limit remain separate steps. -/
theorem actual_factor_moments_L1_tendsto (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      w.1 ∉ Ioc 0 g.T → p w=0) :
    Tendsto (fun n => ∫ tx : ℝ × ℝ,
      |(∫ y in Icc 0 g.initial.Ly, S.density (f n) (tx.1,(tx.2,y)))-
       (∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y)))|
      ∂((volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx)))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ tx : ℝ × ℝ,
      |(∫ y in Icc 0 g.initial.Ly, (S.trajectory (f n)).gridVarianceDensity tx.1 (tx.2,y))-
       (∫ y in Icc 0 g.initial.Ly, g.timeV (tx.1,(tx.2,y))*p (tx.1,(tx.2,y)))|
      ∂((volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx)))) atTop (𝓝 0) := by
  have hvar := S.actual_variance_density_L1_tendsto hg f hf p hlim hsupp
  have hi (n : ℕ) : Integrable (fun w : ℝ × (ℝ × ℝ) => (S.trajectory (f n)).gridVarianceDensity w.1 w.2)
      ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
    simpa only [g.trajectory_variance_sampling_identity] using
      g.continuous_sampled_product_integrable g.timeV hg.V.continuous (f n+1) (Nat.succ_pos (f n))
        (f n) (diagonalPenalty (f n)) (S.trajectory (f n))
  exact ⟨factor_marginal_L1_tendsto volume (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
      (fun n => S.density (f n)) p (fun n => S.density_integrable (f n)) (L1.integrable_coeFn p)
      (S.density_limit_L1_integral f p hlim),
    factor_marginal_L1_tendsto volume (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
      (fun n w => (S.trajectory (f n)).gridVarianceDensity w.1 w.2) (fun w => g.timeV w*p w) hi hvar.1 hvar.2⟩
end SelectedFiniteDensitySequence
end
end LSV
