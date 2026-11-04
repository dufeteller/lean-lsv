import LSV.ActualCenteredPriceCoefficients
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualFactorDissipationIdentification
import LSV.Classical.ActualEntropyHxDensityLimit
import LSV.Classical.ScalarSourceSampling
import LSV.L1ThreeFieldAlgebra

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarCurve

def sampledPriceScore (g : ClassicalPeriodicScalarCurve) (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  g.sampledScalarField n (g.qx) tx / g.sampledMarginal (n+1) tx

theorem sampledPriceScore_measurable (g : ClassicalPeriodicScalarCurve) (n : ℕ) :
    Measurable (g.sampledPriceScore n) :=
  (g.sampledScalarField_measurable n _ g.continuous_qx).div
    (g.sampledScalarField_measurable n g.q g.continuous_q)

theorem sampledPriceScore_bounds_tendsto (g : ClassicalPeriodicScalarCurve) :
    ∃ C : ℝ, 0≤C ∧
      (∀ n, ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx, |g.sampledPriceScore n tx|≤C) ∧
      (∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
        Tendsto (fun n => g.sampledPriceScore n tx) atTop (𝓝 (g.qx tx/g.q tx))) := by
  obtain ⟨C,hC,hb⟩ := g.endpoint_score_uniform_bound
  obtain ⟨_,_,_,hd⟩ := g.sampledScalarField_bounds_tendsto _ g.continuous_qx
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx, tx.1∈Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine ⟨C,hC,?_,?_⟩
  · intro n
    filter_upwards [ht] with tx htt
    have hh : tx.1∈Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ hh
    unfold sampledPriceScore sampledScalarField sampledMarginal
    simp_rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
    exact hb (n+1) (Nat.succ_pos n) i tx.2
  · filter_upwards [ht,hd,g.sampledMarginal_price_ae_tendsto] with tx htt hd' hq
    exact hd'.div hq (ne_of_gt (g.positive_q _ ⟨htt.1.le,htt.2⟩ _))

theorem associatedInversePrice_bounds_tendsto (g : ClassicalPeriodicScalarCurve) :
    ∃ C : ℝ, 0≤C ∧
      (∀ n, ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
        |(g.associatedAveragedPrice n w)⁻¹|≤C) ∧
      (∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
        Tendsto (fun n => (g.associatedAveragedPrice n w)⁻¹) atTop (𝓝 ((g.a w.1)⁻¹))) := by
  obtain ⟨c,C,hc,_,hb⟩ := g.grid_price_uniform_ellipticity
  obtain ⟨_,_,_,ht⟩ := g.associatedAveragedPrice_bounds_tendsto
  refine ⟨c⁻¹,(inv_pos.mpr hc).le,?_,?_⟩
  · intro n
    filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw
    have hh : w.1.1∈Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rw [g.total_grid_time (n+1) (Nat.succ_pos n)]; exact hw.1
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ hh
    unfold associatedAveragedPrice
    rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi,
      abs_of_pos (inv_pos.mpr ((g.averagedCoeff _ _ i).pa _))]
    exact inv_anti₀ hc (hb _ (Nat.succ_pos n) i w.1.2).1
  · exact ht.mono (fun w hw => hw.inv₀ (ne_of_gt (g.positive_a _ _)))
end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def associatedCenteredPriceShift (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.sampledPriceScore n w.1+g.associatedSampledField n g.timeLogX w-S.covarianceMeanField n w.1

def limitAssociatedCenteredPriceShift (L : S.StrongDensityLimit) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.qx w.1/g.q w.1+g.timeLogX (w.1.1,(w.1.2,w.2))-S.limitCovarianceMeanField L w.1

theorem associatedCenteredPriceShift_measurable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Measurable (S.associatedCenteredPriceShift n) :=
  (((g.sampledPriceScore_measurable n).comp measurable_fst).add
    (g.associatedSampledField_measurable n _ (g.smooth_timeLogX hg).continuous)).sub
    ((S.covarianceMeanField_measurable n).comp measurable_fst)

theorem associatedCenteredPriceShift_uniform_bound (hg : g.SmoothFactorTimeProfile) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      |S.associatedCenteredPriceShift n w|≤C := by
  obtain ⟨A,hA,ha,_⟩ := g.sampledPriceScore_bounds_tendsto
  obtain ⟨B,hB,hb,_⟩ := g.associatedSampledField_bounds_tendsto _ (g.smooth_timeLogX hg).continuous
  obtain ⟨C,hC,hc⟩ := S.covarianceMeanField_uniform_bound hg
  refine ⟨A+B+C,by positivity,fun n => ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ha n),hb n,
    Measure.quasiMeasurePreserving_fst.ae (hc n)] with w hw hx hy
  exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (le_refl |S.covarianceMeanField n w.1|)).trans
    (add_le_add (add_le_add hw hx) hy))

theorem associatedCenteredPriceShift_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.associatedCenteredPriceShift n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
  obtain ⟨C,_,hb⟩ := S.associatedCenteredPriceShift_uniform_bound hg
  exact (integrable_const C).mono' (S.associatedCenteredPriceShift_measurable hg n).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb n)

/-- The centered shift converges along the original selected sequence. The
conditional mean limit is already fixed by this same density, not supplied. -/
theorem actual_centered_price_shift_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitAssociatedCenteredPriceShift L) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun j => ∫ w, |S.associatedCenteredPriceShift (L.index j) w-S.limitAssociatedCenteredPriceShift L w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨A,hA,ha,hat⟩ := g.sampledPriceScore_bounds_tendsto
  obtain ⟨B,hB,hb,hbt⟩ := g.associatedSampledField_bounds_tendsto _ (g.smooth_timeLogX hg).continuous
  have hsm : AEStronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => g.qx w.1/g.q w.1)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) :=
    (g.continuous_qx.measurable.comp measurable_fst).div
      (g.continuous_q.measurable.comp measurable_fst) |>.aestronglyMeasurable
  have hs := bounded_multiplier_L1 (fun _ _ => (1:ℝ))
    (fun j (w : (ℝ × ℝ) × ℝ) => g.sampledPriceScore (L.index j) w.1) (fun _ => 1)
    (fun w => g.qx w.1/g.q w.1) A
    (fun _ => integrable_const 1) (integrable_const 1)
    (fun j => ((g.sampledPriceScore_measurable _).comp measurable_fst).aestronglyMeasurable)
    hsm hA (fun j => Measure.quasiMeasurePreserving_fst.ae (ha _))
    ((Measure.quasiMeasurePreserving_fst.ae hat).mono (fun w hw => hw.comp L.strict_index.tendsto_atTop))
    (by simp)
  have hl := g.sampled_multiplier_L1_tendsto g.timeLogX (g.smooth_timeLogX hg).continuous
    L.index L.strict_index.tendsto_atTop (fun _ _ => (1:ℝ)) (fun _ => 1)
    (fun _ => integrable_const 1) (integrable_const 1) (by simp)
  have hn := S.actual_covariance_mean_L1 hg L
  have hnl := price_field_lift_integrable (volume.restrict (Icc 0 g.initial.Ly))
    (activePriceMeasure g.T g.initial.Lx) _ hn.1
  have hnt := price_field_lift_L1 (activePriceMeasure g.T g.initial.Lx)
    (volume.restrict (Icc 0 g.initial.Ly)) (fun j => S.covarianceMeanField (L.index j))
    (S.limitCovarianceMeanField L) (fun _ => S.covarianceMeanField_integrable hg _) hn.1 hn.2
  change Integrable (fun w : (ℝ × ℝ) × ℝ => S.limitCovarianceMeanField L w.1)
    (activeJointMeasure g.T g.initial.Lx g.initial.Ly) at hnl
  change Tendsto (fun j => ∫ w, |S.covarianceMeanField (L.index j) w.1-S.limitCovarianceMeanField L w.1|
    ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) at hnt
  simp only [mul_one] at hs hl
  refine ⟨(hs.1.add hl.1).sub hnl,?_⟩
  have hni (j : ℕ) := price_field_lift_integrable (volume.restrict (Icc 0 g.initial.Ly))
    (activePriceMeasure g.T g.initial.Lx) _ (S.covarianceMeanField_integrable hg (L.index j))
  have hsi (j : ℕ) : Integrable (fun w : (ℝ × ℝ) × ℝ => g.sampledPriceScore (L.index j) w.1)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    have hh : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
        ‖g.sampledPriceScore (L.index j) w.1‖≤A := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ha (L.index j))] with w hw
      exact hw
    exact (integrable_const A : Integrable (fun _ : (ℝ × ℝ) × ℝ => A)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly)).mono'
      ((g.sampledPriceScore_measurable _).comp measurable_fst).aestronglyMeasurable hh
  have hli (j : ℕ) : Integrable (g.associatedSampledField (L.index j) g.timeLogX)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    apply (integrable_const B).mono' (g.associatedSampledField_measurable _ _ (g.smooth_timeLogX hg).continuous).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hb (L.index j)
  exact strong_L1_add_sub _ _ _ _ _ _ hsi hli hni hs.1 hl.1 hnl hs.2 hl.2 hnt

/-- Both price dual coefficients are derived from actual density convergence:
F_n/a_n and R_n F_n. No convergence of gradients or dissipations is assumed. -/
theorem actual_centered_price_coefficients_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    (Integrable (fun w => g.limitCalibratedFlux L.density w/g.a w.1)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun j => ∫ w, |S.associatedCalibratedFlux (L.index j) w/g.associatedAveragedPrice (L.index j) w-
        g.limitCalibratedFlux L.density w/g.a w.1| ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) ∧
    (Integrable (fun w => S.limitAssociatedCenteredPriceShift L w*g.limitCalibratedFlux L.density w)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun j => ∫ w, |S.associatedCenteredPriceShift (L.index j) w*S.associatedCalibratedFlux (L.index j) w-
        S.limitAssociatedCenteredPriceShift L w*g.limitCalibratedFlux L.density w|
          ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) := by
  have hF := (S.limit_flux_integrable_nonnegative hg L.index L.strict_index
    L.density L.strong L.nonnegative L.support).1
  have hFn := fun j => (S.associated_flux_integrable_nonnegative hg (L.index j)).1
  have hFt := S.actual_calibrated_flux_L1_tendsto hg L.index L.strict_index
    L.density L.strong L.nonnegative L.support
  obtain ⟨A,hA,ha,hat⟩ := g.associatedInversePrice_bounds_tendsto
  have hi := bounded_multiplier_L1 (fun j => S.associatedCalibratedFlux (L.index j))
    (fun j w => (g.associatedAveragedPrice (L.index j) w)⁻¹)
    (g.limitCalibratedFlux L.density) (fun w => (g.a w.1)⁻¹) A hFn hF
    (fun j => ((g.associatedAveragedPrice_measurable _).inv).aestronglyMeasurable)
    ((g.smooth_a.continuous.measurable.comp measurable_fst).inv).aestronglyMeasurable hA
    (fun j => ha _) (hat.mono (fun w hw => hw.comp L.strict_index.tendsto_atTop)) hFt
  have hR := S.actual_centered_price_shift_L1 hg L
  obtain ⟨C,hC,hc⟩ := S.associatedCenteredPriceShift_uniform_bound hg
  have hr := bounded_moment_product_L1
    (fun j => S.associatedCenteredPriceShift (L.index j))
    (fun j => S.associatedCalibratedFlux (L.index j))
    (S.limitAssociatedCenteredPriceShift L) (g.limitCalibratedFlux L.density) C
    (fun j => S.associatedCenteredPriceShift_integrable hg _) hFn hR.1 hF hC (fun j => hc _)
    hR.2 hFt
  refine ⟨?_,hr⟩
  simpa only [div_eq_mul_inv,mul_comm] using hi
end ClassicalSelectedFiniteDensitySequence
end
end LSV
