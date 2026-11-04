import LSV.Classical.ActualTimewiseLawTransfer
import LSV.Classical.ActualTorusVariance
import LSV.Classical.ActualSourceMomentBounds
import LSV.Classical.ActualContinuousWeightIntegrability

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Exact mass of the actual calibrated flux at almost every time. The
spatial flux integrability is derived from calibration of the same density. -/
theorem actual_calibrated_flux_mass_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z : ℝ × ℝ => g.limitCalibratedFlux L.density ((t,z.1),z.2))
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
        0 ≤ g.limitCalibratedFlux L.density ((t,z.1),z.2)) ∧
      (∫ z, g.limitCalibratedFlux L.density ((t,z.1),z.2)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)=1 := by
  let μ := volume.restrict (Icc 0 g.initial.Lx)
  let ν := volume.restrict (Icc 0 g.initial.Ly)
  have hle : (activeTimeMeasure g.T).prod (μ.prod ν) ≤
      (volume : Measure ℝ).prod (μ.prod ν) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hip := (L1.integrable_coeFn L.density).mono_measure hle
  have hiV := (S.continuous_weight_actual_density_integrable L g.timeV hg.V.continuous).mono_measure hle
  have hp0 := L.nonnegative.filter_mono (ae_mono hle)
  have hpm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have he : compactTimeMeasure g.T=activeTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm
  have hmass := S.actual_density_mass_timewise hg L
  rw [he] at hmass
  filter_upwards [hip.prod_right_ae,hiV.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hpm,hmass] with t hpt hVt hp0t hpmt hmt
  let P := fun z : ℝ × ℝ => L.density (t,z)
  let V := fun z : ℝ × ℝ => g.timeV (t,z)
  let Q := fun x : ℝ => g.q (t,x)
  have hpmt' : (fun x => ∫ y, P (x,y) ∂ν)=ᵐ[μ] Q := hpmt
  have hF := Calibration.integrable_flux_nonnegative_marginal P V Q hpt hp0t
    (ae_of_all _ (fun z _ => (g.coeff t).pV z)) hVt hpmt
  refine ⟨hF.1,hF.2.2.1,?_⟩
  change (∫ z, Calibration.flux P V Q z ∂μ.prod ν)=1
  rw [integral_prod _ hF.1,integral_congr_ae hF.2.1]
  calc (∫ x, Q x ∂μ) = ∫ x, ∫ y, P (x,y) ∂ν ∂μ := integral_congr_ae hpmt'.symm
    _ = ∫ z, P z ∂μ.prod ν := (integral_prod _ hpt).symm
    _ = 1 := hmt

/-- The variance moment under the actual probability law is controlled
by the local-variance bound, not by an inverse conditional mean. -/
theorem actual_variance_moment_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (aMax : ℝ)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, g.a (t,x)≤aMax) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun z => S.torusEffectiveVariance L (t,z))
        (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
      (∫ z, S.torusEffectiveVariance L (t,z)
        ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤aMax := by
  have he : activeTimeMeasure g.T=compactTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))
  have hmass := S.actual_calibrated_flux_mass_timewise hg L
  rw [he] at hmass
  have hM := Measure.ae_ae_of_ae_prod (S.positiveConditionalMoment_eq_ae hg L)
  rw [he] at hM
  have hwi := S.rectangularEffectiveVariance_weighted_integrable hg L
  have ht := S.quotientField_timewise_integral hg L (S.rectangularEffectiveVariance L)
    (S.rectangularEffectiveVariance_measurable hg L) hwi
  have hli := (S.torusEffectiveVariance_law_integrable hg L).ae_of_compProd
  filter_upwards [hmass,hM,ht,hli,hwi.prod_right_ae,
    ae_restrict_mem measurableSet_Icc] with t hFt hMt htransfer hint hweight htT
  refine ⟨hint,?_⟩
  change (∫ z, quotientBorelField g.initial.Lx g.initial.Ly
    (S.rectangularEffectiveVariance L) (t,z) ∂(S.torusLawReal hg L t : Measure _))≤aMax
  rw [htransfer]
  have hflux : (fun z : ℝ × ℝ => L.density (t,z)*S.rectangularEffectiveVariance L (t,z))
      =ᵐ[rectangleMeasure g.initial.Lx g.initial.Ly]
      (fun z => g.a (t,z.1)*g.limitCalibratedFlux L.density ((t,z.1),z.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hMt] with z hz
    change L.density (t,z)*(g.a (t,z.1)*g.timeV (t,z)/S.positiveConditionalMoment L (t,z.1))=
      g.a (t,z.1)*(g.timeV (t,z)*L.density (t,z)/g.limitConditionalMoment L.density (t,z.1))
    rw [hz]
    ring
  rw [integral_congr_ae hflux]
  have hb := integral_mono_ae (hweight.congr hflux) (hFt.1.const_mul aMax)
    (hFt.2.1.mono (fun z hz => mul_le_mul_of_nonneg_right (ha t htT z.1) hz))
  rw [integral_const_mul,hFt.2.2,mul_one] at hb
  exact hb

end ClassicalSelectedFiniteDensitySequence
end
end LSV
