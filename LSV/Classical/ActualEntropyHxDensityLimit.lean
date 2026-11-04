import LSV.ActualEntropyHxDensityLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualLimitSourceFields
import LSV.Classical.AssociatedPriceSampling

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem covarianceMeanField_measurable (n : ℕ) : Measurable (S.covarianceMeanField n) := by
  have hm := finiteCellStep_parameter_measurable (g.tau (n+1))
    (fun i : Fin (n+1) => fun z : ℝ × ℝ => ((S.trajectory n).D i.succ).n z.1)
    (fun i => (((S.trajectory n).D i.succ).smooth_n.continuous.comp continuous_fst).measurable)
  change Measurable (fun tx : ℝ × ℝ => finiteCellStep (g.tau (n+1))
    (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).n tx.2) tx.1)
  exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a:=(0:ℝ)))))

theorem covarianceMeanField_uniform_bound (hg : g.SmoothFactorTimeProfile) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
      |S.covarianceMeanField n tx|≤C := by
  obtain ⟨lo,hlo,hl⟩ := S.sourceMoment_variance_positive_lower hg
  obtain ⟨C,hC,hb⟩ := S.sourceMoment_uniform_bound
    (fun w => g.timeV w*g.timeLogX w) (hg.V.continuous.mul (g.smooth_timeLogX hg).continuous)
  refine ⟨C/lo,div_nonneg hC hlo.le,?_⟩
  intro n
  filter_upwards [hl n,hb n,S.covarianceMeanField_actual_moments n] with tx hx hy he
  rw [he,abs_div,abs_of_pos (hlo.trans_le hx)]
  exact (div_le_div_of_nonneg_right hy (hlo.trans_le hx).le).trans
    (div_le_div_of_nonneg_left hC hlo hx)

theorem covarianceMeanField_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.covarianceMeanField n) (activePriceMeasure g.T g.initial.Lx) := by
  obtain ⟨C,_,hb⟩ := S.covarianceMeanField_uniform_bound hg
  exact (integrable_const C).mono' (S.covarianceMeanField_measurable n).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb n)

def entropyHxDensity (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.associatedAveragedPrice n w *
    (g.associatedSampledField n g.timeLogX w-S.covarianceMeanField n w.1)^2 *
      S.associatedCalibratedFlux n w

def limitEntropyHxDensity (L : S.StrongDensityLimit) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.a w.1*(g.timeLogX (w.1.1,(w.1.2,w.2))-S.limitCovarianceMeanField L w.1)^2 *
    g.limitCalibratedFlux L.density w

theorem entropyHxDensity_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.entropyHxDensity n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
  obtain ⟨A,hA,hAb,_⟩ := g.associatedAveragedPrice_bounds_tendsto
  obtain ⟨B,hB,hBb,_⟩ := g.associatedSampledField_bounds_tendsto g.timeLogX (g.smooth_timeLogX hg).continuous
  obtain ⟨C,hC,hCb⟩ := S.covarianceMeanField_uniform_bound hg
  have hm : AEStronglyMeasurable (fun w => g.associatedAveragedPrice n w *
      (g.associatedSampledField n g.timeLogX w-S.covarianceMeanField n w.1)^2)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) :=
    (g.associatedAveragedPrice_measurable n).aestronglyMeasurable.mul
      (((g.associatedSampledField_measurable n g.timeLogX (g.smooth_timeLogX hg).continuous).sub
        ((S.covarianceMeanField_measurable n).comp measurable_fst)).aestronglyMeasurable.pow 2)
  apply ((S.associated_flux_integrable_nonnegative hg n).1).bdd_mul hm
  filter_upwards [hAb n,hBb n,Measure.quasiMeasurePreserving_fst.ae (hCb n)] with w ha hb hc
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg
    (g.associatedSampledField n g.timeLogX w-S.covarianceMeanField n w.1))]
  have hd : |g.associatedSampledField n g.timeLogX w-S.covarianceMeanField n w.1| ≤ B+C :=
    (abs_sub _ _).trans (add_le_add hb hc)
  have hs : (g.associatedSampledField n g.timeLogX w-S.covarianceMeanField n w.1)^2 ≤ (B+C)^2 := by
    have hh := mul_le_mul hd hd (abs_nonneg _) (add_nonneg hB hC)
    simpa only [← sq,sq_abs] using hh
  exact mul_le_mul ha hs (sq_nonneg _) hA

/-- The complete quadratic Hx density, with actual averaged a, calibrated
flux and conditional centering, converges for the SAME constructed limit. -/
theorem actual_entropyHx_density_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitEntropyHxDensity L) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun j => ∫ w,
        |S.entropyHxDensity (L.index j) w-S.limitEntropyHxDensity L w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨A,hA,hAb,hAt⟩ := g.associatedAveragedPrice_bounds_tendsto
  obtain ⟨B,hB,hBb,hBt⟩ := g.associatedSampledField_bounds_tendsto g.timeLogX (g.smooth_timeLogX hg).continuous
  obtain ⟨C,hC,hCb⟩ := S.covarianceMeanField_uniform_bound hg
  have hn := S.actual_covariance_mean_L1 hg L
  have hFn := fun j => (S.associated_flux_integrable_nonnegative hg (L.index j)).1
  have hF := (S.limit_flux_integrable_nonnegative hg L.index L.strict_index
    L.density L.strong L.nonnegative L.support).1
  have hnn (j : ℕ) : Integrable (fun w : (ℝ × ℝ) × ℝ => S.covarianceMeanField (L.index j) w.1)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) :=
    price_field_lift_integrable _ _ _ (S.covarianceMeanField_integrable hg _)
  have hnl : Integrable (fun w : (ℝ × ℝ) × ℝ => S.limitCovarianceMeanField L w.1)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := price_field_lift_integrable _ _ _ hn.1
  have hnt := price_field_lift_L1 (activePriceMeasure g.T g.initial.Lx)
    (volume.restrict (Icc 0 g.initial.Ly)) (fun j => S.covarianceMeanField (L.index j))
    (S.limitCovarianceMeanField L) (fun j => S.covarianceMeanField_integrable hg _) hn.1 hn.2
  apply centered_flux_source_L1
    (fun j => S.associatedCalibratedFlux (L.index j))
    (fun j => g.associatedAveragedPrice (L.index j))
    (fun j => g.associatedSampledField (L.index j) g.timeLogX)
    (fun j w => S.covarianceMeanField (L.index j) w.1)
    (g.limitCalibratedFlux L.density) (fun w => g.a w.1)
    (fun w => g.timeLogX (w.1.1,(w.1.2,w.2)))
    (fun w => S.limitCovarianceMeanField L w.1) A B C hFn hF hnn hnl
    (fun j => (g.associatedAveragedPrice_measurable _).aestronglyMeasurable)
    (fun j => (g.associatedSampledField_measurable _ _ (g.smooth_timeLogX hg).continuous).aestronglyMeasurable)
    (g.smooth_a.continuous.comp continuous_fst).aestronglyMeasurable
    ((g.smooth_timeLogX hg).continuous.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable
    hA hB hC
  · intro j
    exact (hAb _).and ((hBb _).and (Measure.quasiMeasurePreserving_fst.ae (hCb _)))
  · exact hAt.mono (fun w hw => hw.comp L.strict_index.tendsto_atTop)
  · exact hBt.mono (fun w hw => hw.comp L.strict_index.tendsto_atTop)
  · exact S.actual_calibrated_flux_L1_tendsto hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  · exact hnt
end ClassicalSelectedFiniteDensitySequence

end
end LSV
