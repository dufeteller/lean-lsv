import LSV.Classical.WholeSpaceGaussianGenerator
import LSV.Classical.WholeSpaceGaussianFluxL1

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

def timeGaussianHeatPairing (ε : ℝ) (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  (ε/2*(partialX (partialX φ) w.2+partialY (partialY φ) w.2))*C.timeGaussianDensity ε w

def timeGaussianFluxPairing (ε : ℝ) (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ∑i : Fin 4,spatialGeneratorJet φ i w.2*C.timeGaussianFluxVector ε i w

theorem timeGaussianHeatPairing_integrable (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (C.timeGaussianHeatPairing ε φ) ((compactTimeMeasure d.T).prod volume) := by
  have hs : Continuous (fun z=>ε/2*(partialX (partialX φ) z+partialY (partialY φ) z)):=
    ((smooth_partialX _ (smooth_partialX _ hφ)).continuous.add
      (smooth_partialY _ (smooth_partialY _ hφ)).continuous).const_mul _
  have hk : HasCompactSupport (fun z=>ε/2*(partialX (partialX φ) z+partialY (partialY φ) z)):=by
    apply ((spatialTestJet_compact φ hc 3).add (spatialTestJet_compact φ hc 5)).mono
    intro z hz
    change ε/2*(partialX (partialX φ) z+partialY (partialY φ) z)≠0 at hz
    change partialX (partialX φ) z+partialY (partialY φ) z≠0
    intro he
    exact hz (by rw [he,mul_zero])
  obtain ⟨B,hB⟩:=hs.bounded_above_of_compact_support hk
  exact (C.timeGaussianDensity_integrable_spacetime_mass ε hε).1.bdd_mul
    (hs.comp continuous_snd).aestronglyMeasurable (ae_of_all _ (fun w=>hB w.2))

theorem timeGaussianFluxPairing_integrable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (φ : ℝ×ℝ→ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (C.timeGaussianFluxPairing ε φ) ((compactTimeMeasure d.T).prod volume) := by
  apply integrable_finsetSum
  intro i _
  obtain ⟨B,hB⟩:=(spatialGeneratorJet_smooth φ hφ i).continuous.bounded_above_of_compact_support
    (spatialGeneratorJet_compact φ hc i)
  exact (C.timeGaussianFluxVector_integrable_norm_le H ε hε i).1.bdd_mul
    ((spatialGeneratorJet_smooth φ hφ i).continuous.comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ (fun w=>hB w.2))

theorem timeGaussianGenerator_density_integrable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (φ : ℝ×ℝ→ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun w=>C.timeGaussianDensity ε w*C.timeGaussianGenerator ε φ w)
      ((compactTimeMeasure d.T).prod volume) := by
  apply ((C.timeGaussianHeatPairing_integrable ε hε φ hφ hc).add
    (C.timeGaussianFluxPairing_integrable H ε hε φ hφ hc)).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with w hw
  exact (C.timeGaussianGenerator_flux_identity ε hε φ w hw.1).symm

/-- The constructed smoothed density solves the genuine linear generator
equation, including its initial convolution and its derived heat covariance.
The generator is integrable by the original L1 occupation budgets alone. -/
theorem timeGaussianDensity_generator_equation (H : WholeSpaceGeneratorFluxes C)
    (R : ℝ) (hR : R∈Icc 0 d.T) (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫z,φ z*C.timeGaussianDensity ε (R,z))=
      (∫z,φ z*spatialGaussianLawDensity μ₀ ε z)+
      ∫s in 0..R,∫z,C.timeGaussianDensity ε (s,z)*C.timeGaussianGenerator ε φ (s,z) := by
  have hheat:=C.timeGaussianHeatPairing_integrable ε hε φ hφ hc
  have hflux:=C.timeGaussianFluxPairing_integrable H ε hε φ hφ hc
  have hs : volume.restrict (Ioc 0 R)≤compactTimeMeasure d.T:=by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le,hs.2.trans hR.2⟩
  have hiheat : IntervalIntegrable (fun s=>∫z,C.timeGaussianHeatPairing ε φ (s,z)) volume 0 R:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.1]
    exact hheat.integral_prod_left.mono_measure hs
  have hiflux : IntervalIntegrable (fun s=>∫z,C.timeGaussianFluxPairing ε φ (s,z)) volume 0 R:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.1]
    exact hflux.integral_prod_left.mono_measure hs
  have he : (∫s in 0..R,∫z,C.timeGaussianDensity ε (s,z)*C.timeGaussianGenerator ε φ (s,z))=
      (∫s in 0..R,∫z,C.timeGaussianHeatPairing ε φ (s,z))+
      ∫s in 0..R,∫z,C.timeGaussianFluxPairing ε φ (s,z) := by
    rw [←intervalIntegral.integral_add hiheat hiflux]
    rw [intervalIntegral.integral_of_le hR.1,intervalIntegral.integral_of_le hR.1]
    apply integral_congr_ae
    filter_upwards [hheat.prod_right_ae.filter_mono (ae_mono hs),
      hflux.prod_right_ae.filter_mono (ae_mono hs),ae_restrict_mem measurableSet_Ioc]
      with s hhs hfs ht
    rw [←integral_add hhs hfs]
    exact integral_congr_ae (ae_of_all _ (fun z=>C.timeGaussianGenerator_flux_identity ε hε φ (s,z) ht.1.le))
  rw [he]
  have hh:=C.timeGaussianDensity_flux_equation H R hR ε hε φ hφ hc
  change (∫z,φ z*C.timeGaussianDensity ε (R,z))=
    (∫z,φ z*spatialGaussianLawDensity μ₀ ε z)+
    (∫s in 0..R,∫z,C.timeGaussianHeatPairing ε φ (s,z))+
    ∫s in 0..R,∫z,C.timeGaussianFluxPairing ε φ (s,z) at hh
  linarith only [hh]

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
