import LSV.AssociatedPriceSampling

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarCurve

def timeCorrelationEta (g : SmoothPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.timeRho w*g.timeEta (w.1,w.2.2)

def limitMixedFlux (g : SmoothPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.timeCorrelationEta (w.1.1,(w.1.2,w.2))*(Real.sqrt (g.a w.1)*g.limitMixedCore p w)

/-- Multiplication by sqrt of the actual averaged price coefficient is
strongly consistent, with all coefficient bounds and limits proved above. -/
theorem price_root_multiplier_L1_tendsto (g : SmoothPeriodicScalarCurve)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (un : ℕ → (ℝ × ℝ) × ℝ → ℝ) (u : (ℝ × ℝ) × ℝ → ℝ)
    (hun : ∀ n, Integrable (un n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hu : Integrable u (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hL1 : Tendsto (fun n => ∫ w, |un n w-u w| ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) :
    Integrable (fun w => Real.sqrt (g.a w.1)*u w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w, |Real.sqrt (g.associatedAveragedPrice (f n) w)*un n w-Real.sqrt (g.a w.1)*u w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound,ht⟩ := g.associatedPriceRoot_bounds_tendsto
  exact bounded_multiplier_L1 un (fun n w => Real.sqrt (g.associatedAveragedPrice (f n) w)) u
    (fun w => Real.sqrt (g.a w.1)) C hun hu
    (fun n => (Real.continuous_sqrt.measurable.comp (g.associatedAveragedPrice_measurable (f n))).aestronglyMeasurable)
    (Real.continuous_sqrt.comp (g.smooth_a.continuous.comp continuous_fst)).aestronglyMeasurable hC
    (fun n => hbound (f n)) (ht.mono (fun w hw => hw.comp hf)) hL1
end SmoothPeriodicScalarCurve
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

def gridMixedFlux (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).C0 z) t
end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def associatedMixedFlux (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.associatedSampledField n g.timeCorrelationEta w*
    (Real.sqrt (g.associatedAveragedPrice n w)*S.associatedMixedCore n w)

/-- Full mixed flux convergence for the same density limit, including
correlation, factor diffusion and the actual averaged price coefficient. -/
theorem associated_mixed_flux_L1_tendsto (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) :
    Integrable (g.limitMixedFlux p) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ, |S.associatedMixedFlux (f n) w-g.limitMixedFlux p w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  have hc := S.associated_mixed_core_L1_tendsto hg f hf p hlim hp0 hsupp
  have hprice := g.price_root_multiplier_L1_tendsto f hf.tendsto_atTop
    (fun n => S.associatedMixedCore (f n)) (g.limitMixedCore p) hc.2.1 hc.1 hc.2.2
  obtain ⟨C,_,hbound,_⟩ := g.associatedPriceRoot_bounds_tendsto
  have hi (n : ℕ) : Integrable (fun w => Real.sqrt (g.associatedAveragedPrice (f n) w)*S.associatedMixedCore (f n) w)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) :=
    (hc.2.1 n).bdd_mul
      (Real.continuous_sqrt.measurable.comp (g.associatedAveragedPrice_measurable (f n))).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hbound (f n))
  have hF : Continuous g.timeCorrelationEta := hg.rho.continuous.mul
    (hg.eta.continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  exact g.sampled_multiplier_L1_tendsto g.timeCorrelationEta hF f hf.tendsto_atTop _ _ hi hprice.1 hprice.2

/-- This coefficient product equals C0 of the solved finite equations on
each actual time cell. -/
theorem associated_mixed_flux_equals_finite (n : ℕ) (w : (ℝ × ℝ) × ℝ) (ht : w.1.1 ∈ Ioc 0 g.T) :
    S.associatedMixedFlux n w=(S.trajectory n).gridMixedFlux w.1.1 (w.1.2,w.2) := by
  let s := S.trajectory n
  have ht' : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact ht
  obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 ht'
  have ha : (s.D i.succ).a=(g.averagedCoeff (n+1) (Nat.succ_pos n) i).a := by rw [s.candidate_eq i]; rfl
  have hr : (s.D i.succ).rho=(g.coeff (g.time (n+1) i.succ)).rho := by rw [s.candidate_eq i]; rfl
  have he : (s.D i.succ).eta=(g.coeff (g.time (n+1) i.succ)).eta := by rw [s.candidate_eq i]; rfl
  unfold associatedMixedFlux
  rw [S.associated_mixed_core_equals_finite n w ht]
  unfold SmoothPeriodicScalarCurve.associatedSampledField SmoothPeriodicScalarCurve.sampledField
    SmoothPeriodicScalarCurve.associatedAveragedPrice PeriodicScalarGrid.FiniteFourierTrajectory.gridMixedCore
    PeriodicScalarGrid.FiniteFourierTrajectory.gridMixedFlux
  simp_rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi]
  simp_rw [finiteCellStep_on_cell _ (g.toScalarGrid (n+1) (Nat.succ_pos n)).positive_tau _ i w.1.1 hi]
  unfold SmoothPeriodicScalarCurve.timeCorrelationEta SmoothPeriodicScalarCurve.timeRho SmoothPeriodicScalarCurve.timeEta
    TorusLSVData.C0 TorusLSVData.aw
  change (g.coeff (g.time (n+1) i.succ)).rho (w.1.2,w.2)*(g.coeff (g.time (n+1) i.succ)).eta w.2*
    (Real.sqrt ((g.averagedCoeff (n+1) (Nat.succ_pos n) i).a w.1.2)*(Real.sqrt ((s.D i.succ).w (w.1.2,w.2))*(s.D i.succ).p (w.1.2,w.2))) =
    (s.D i.succ).rho (w.1.2,w.2)*(s.D i.succ).eta w.2*Real.sqrt ((s.D i.succ).a w.1.2*(s.D i.succ).w (w.1.2,w.2))*(s.D i.succ).p (w.1.2,w.2)
  rw [ha,hr,he,Real.sqrt_mul ((g.averagedCoeff (n+1) (Nat.succ_pos n) i).pa _).le]
  ring
/-- Strong convergence of the true finite C0 flux follows from the exact
cell identity; no separately reconstructed mixed flux is substituted. -/
theorem finite_mixed_flux_L1_tendsto (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) :
    Integrable (g.limitMixedFlux p) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ,
      |(S.trajectory (f n)).gridMixedFlux w.1.1 (w.1.2,w.2)-g.limitMixedFlux p w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨hi,hc⟩ := S.associated_mixed_flux_L1_tendsto hg f hf p hlim hp0 hsupp
  refine ⟨hi,?_⟩
  have he (n : ℕ) : (∫ w : (ℝ × ℝ) × ℝ,
      |(S.trajectory (f n)).gridMixedFlux w.1.1 (w.1.2,w.2)-g.limitMixedFlux p w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)=
      (∫ w : (ℝ × ℝ) × ℝ, |S.associatedMixedFlux (f n) w-g.limitMixedFlux p w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    apply integral_congr_ae
    filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw
    rw [S.associated_mixed_flux_equals_finite (f n) w hw.1]
  simpa only [he] using hc

/-- The density and full finite mixed-flux limits are obtained jointly
from the same solved finite family. -/
theorem exists_common_actual_mixed_limit (hg : g.SmoothFactorTimeProfile) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      Tendsto (S.densityL1 ∘ f) atTop (𝓝 p) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) ∧
      ((fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure g.T g.initial.Lx] g.q) ∧
      Integrable (g.limitMixedFlux p) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ,
        |(S.trajectory (f n)).gridMixedFlux w.1.1 (w.1.2,w.2)-g.limitMixedFlux p w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨f,hf,p,hlim,_,_,hpos,hsupp,_⟩ := S.density_positive_strong_ae_subsequence hg
  exact ⟨f,hf,p,hlim,hpos,hsupp,S.active_prescribed_marginal f hf p hlim,
    S.finite_mixed_flux_L1_tendsto hg f hf p hlim hpos hsupp⟩
end SelectedFiniteDensitySequence
end
end LSV
