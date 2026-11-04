import LSV.Classical.WholeSpaceGaussianStrongPairing
import LSV.SpatialL1TimePrimitive

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The actual Gaussian density is the strong L1 primitive of its actual
adjoint source. This is deduced from the original weak equation, genuine
Gaussian integration by parts and the original occupation integrability. -/
theorem timeGaussianDensity_strong_primitive (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (R : ℝ) (hR : R∈Icc 0 d.T) :
    (∀ᵐz∂volume,C.timeGaussianDensity ε (R,z)=spatialGaussianLawDensity μ₀ ε z+
      ∫s in 0..R,C.timeGaussianStrongSource ε (s,z)) ∧
    (∫z,|C.timeGaussianDensity ε (R,z)-spatialGaussianLawDensity μ₀ ε z|)≤
      ∫s in 0..R,∫z,|C.timeGaussianStrongSource ε (s,z)| := by
  have hs : volume.restrict (Ioc 0 R)≤compactTimeMeasure d.T:=by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le,hs.2.trans hR.2⟩
  have hi : Integrable (C.timeGaussianStrongSource ε)
      ((volume.restrict (Ioc 0 R)).prod volume):=
    (C.timeGaussianStrongSource_integrable H ε hε).mono_measure
      (Measure.prod_mono hs le_rfl)
  have hp:=(C.timeGaussianDensity_integrable_mass ε hε R hR.1).1
  have hp₀:=(spatialGaussianLawDensity_integrable_mass μ₀ ε hε).1
  have he : ∀φ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫z,φ z*C.timeGaussianDensity ε (R,z))=
        (∫z,φ z*spatialGaussianLawDensity μ₀ ε z)+
          ∫s in Ioc 0 R,(∫z,φ z*C.timeGaussianStrongSource ε (s,z)) := by
    intro φ hφ hc
    have hheat:=(C.timeGaussianHeatPairing_integrable ε hε φ hφ hc).integral_prod_left.mono_measure hs
    have hflux:=(C.timeGaussianFluxPairing_integrable H ε hε φ hφ hc).integral_prod_left.mono_measure hs
    have heq:=C.timeGaussianDensity_flux_equation H R hR ε hε φ hφ hc
    change (∫z,φ z*C.timeGaussianDensity ε (R,z))=
      (∫z,φ z*spatialGaussianLawDensity μ₀ ε z)+
        (∫s in 0..R,∫z,C.timeGaussianHeatPairing ε φ (s,z))+
        ∫s in 0..R,∫z,C.timeGaussianFluxPairing ε φ (s,z) at heq
    rw [intervalIntegral.integral_of_le hR.1,intervalIntegral.integral_of_le hR.1] at heq
    rw [heq,add_assoc,←integral_add hheat hflux]
    congr 1
    apply integral_congr_ae
    filter_upwards [(C.timeGaussianStrongSource_test_pairing H ε hε φ hφ hc).filter_mono (ae_mono hs)]
      with s hs
    exact hs.symm
  have hh:=spatial_L1_primitive_of_test_identity (volume.restrict (Ioc 0 R))
    (C.timeGaussianStrongSource ε) hi (fun z=>C.timeGaussianDensity ε (R,z))
    (spatialGaussianLawDensity μ₀ ε) hp hp₀ he
  simpa only [intervalIntegral.integral_of_le hR.1] using hh

/-- On every time interval, the same source gives the real density increment
and its L1 bound. No temporal smoothness of the original coefficients is used. -/
theorem timeGaussianDensity_strong_increment (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (s t : ℝ) (hs : s∈Icc 0 d.T)
    (hst : s≤t) (ht : t≤d.T) :
    (∀ᵐz∂volume,C.timeGaussianDensity ε (t,z)=C.timeGaussianDensity ε (s,z)+
      ∫u in s..t,C.timeGaussianStrongSource ε (u,z)) ∧
    (∫z,|C.timeGaussianDensity ε (t,z)-C.timeGaussianDensity ε (s,z)|)≤
      ∫u in s..t,∫z,|C.timeGaussianStrongSource ε (u,z)| := by
  have hstμ : volume.restrict (Ioc s t)≤compactTimeMeasure d.T:=by
    apply Measure.restrict_mono _ le_rfl
    intro u hu
    exact ⟨hs.1.trans hu.1.le,hu.2.trans ht⟩
  have h0sμ : volume.restrict (Ioc 0 s)≤compactTimeMeasure d.T:=by
    apply Measure.restrict_mono _ le_rfl
    intro u hu
    exact ⟨hu.1.le,hu.2.trans hs.2⟩
  have hG:=C.timeGaussianStrongSource_integrable H ε hε
  have hi:=hG.mono_measure (Measure.prod_mono hstμ le_rfl)
  have he : ∀ᵐz∂volume,C.timeGaussianDensity ε (t,z)=C.timeGaussianDensity ε (s,z)+
      ∫u in s..t,C.timeGaussianStrongSource ε (u,z) := by
    filter_upwards [(C.timeGaussianDensity_strong_primitive H ε hε t ⟨hs.1.trans hst,ht⟩).1,
      (C.timeGaussianDensity_strong_primitive H ε hε s hs).1,hG.prod_left_ae] with z htz hsz hiz
    have hi0s : IntervalIntegrable (fun u=>C.timeGaussianStrongSource ε (u,z)) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      exact hiz.mono_measure h0sμ
    have hist : IntervalIntegrable (fun u=>C.timeGaussianStrongSource ε (u,z)) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      exact hiz.mono_measure hstμ
    have hh:=intervalIntegral.integral_add_adjacent_intervals hi0s hist
    linarith only [htz,hsz,hh]
  refine ⟨he,?_⟩
  have heabs : (∫z,|C.timeGaussianDensity ε (t,z)-C.timeGaussianDensity ε (s,z)|)=
      ∫z,‖∫u in Ioc s t,C.timeGaussianStrongSource ε (u,z)‖ := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz,add_sub_cancel_left,intervalIntegral.integral_of_le hst,Real.norm_eq_abs]
  rw [heabs,intervalIntegral.integral_of_le hst]
  calc
    _≤∫z,(∫u in Ioc s t,‖C.timeGaussianStrongSource ε (u,z)‖) :=
      integral_mono hi.integral_prod_right.norm hi.norm.integral_prod_right
        (fun z=>norm_integral_le_integral_norm _)
    _=∫u in Ioc s t,(∫z,‖C.timeGaussianStrongSource ε (u,z)‖) :=
      (integral_integral_swap hi.norm).symm
    _=_:=by simp only [Real.norm_eq_abs]

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
