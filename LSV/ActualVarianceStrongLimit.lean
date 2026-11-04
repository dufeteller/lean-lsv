import LSV.SampledProductsStrongLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The true variance-density numerator of the solved finite cells. -/
def gridVarianceDensity (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).V z*(s.D i.succ).p z) t
end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SmoothPeriodicScalarCurve

theorem trajectory_variance_sampling_identity (g : SmoothPeriodicScalarCurve)
    (N : ℕ) (hN : 0 < N) (m : ℕ) (κ : ℝ)
    (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) :
    s.gridVarianceDensity t z=s.gridSampledProduct g.timeV t z := by
  have hV (i : Fin N) : (s.D i.succ).V=(g.coeff (g.time N i.succ)).V := by
    rw [s.candidate_eq i]
    rfl
  unfold PeriodicScalarGrid.FiniteFourierTrajectory.gridVarianceDensity
    PeriodicScalarGrid.FiniteFourierTrajectory.gridSampledProduct
  congr 1
  funext i
  rw [hV i]
  have ht : ((i.val:ℝ)+1)*(g.toScalarGrid N hN).tau=g.time N i.succ := by
    simp only [time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    rfl
  rw [ht]
  rfl
end SmoothPeriodicScalarCurve
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Convert the actual strong L1 limit into its real-integral statement,
without changing its representative or extracting another sequence. -/
theorem density_limit_L1_integral (f : ℕ → ℕ)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p)) :
    Tendsto (fun n => ∫ w, |S.density (f n) w-p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => dist (S.densityL1 (f n)) p) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,dist_self] using hlim.dist (tendsto_const_nhds (x := p))
  have he (n : ℕ) : dist (S.densityL1 (f n)) p=(∫ w, |S.density (f n) w-p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(S.density_integrable (f n)).coeFn_toL1] with w hw
    simpa only [Real.dist_eq,densityL1] using congrArg (fun a => |a-p w|) hw
  simpa only [he] using hd

/-- Strong convergence of the ACTUAL variance numerators is a consequence
of the density limit and coefficient sampling, not an added assumption. -/
theorem actual_variance_density_L1_tendsto (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      w.1 ∉ Ioc 0 g.T → p w=0) :
    Integrable (fun w => g.timeV w*p w) ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ), |(S.trajectory (f n)).gridVarianceDensity w.1 w.2-g.timeV w*p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  have hh := S.sampled_products_L1_tendsto g.timeV hg.V.continuous f hf.tendsto_atTop p
    (L1.integrable_coeFn p) hsupp (S.density_limit_L1_integral f p hlim)
  simpa only [g.trajectory_variance_sampling_identity] using hh

/-- A common density/variance-product limit is constructed for the genuine
finite solutions, with positivity and temporal support retained. -/
theorem exists_common_density_variance_limit (hg : g.SmoothFactorTimeProfile) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      Tendsto (S.densityL1 ∘ f) atTop (𝓝 p) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) ∧
      Integrable (fun w => g.timeV w*p w) ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ), |(S.trajectory (f n)).gridVarianceDensity w.1 w.2-g.timeV w*p w|
        ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  obtain ⟨f,hf,p,hlim,_,_,hpos,hsupp,_⟩ := S.density_positive_strong_ae_subsequence hg
  exact ⟨f,hf,p,hlim,hpos,hsupp,S.actual_variance_density_L1_tendsto hg f hf p hlim hsupp⟩
end SelectedFiniteDensitySequence
end
end LSV
