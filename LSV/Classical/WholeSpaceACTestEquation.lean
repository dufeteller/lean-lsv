import LSV.Classical.WholeSpaceBoundedTestEquation
import LSV.SpatialACFluxEquation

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
    (H : WholeSpaceGeneratorFluxes C)
include H

theorem generatorFluxVector_measurable (i : Fin 4) :
    Measurable (d.wholeSpaceGeneratorFluxVector C.density i) := by
  have hA : Measurable (fun w : ℝ×(ℝ×ℝ)=>d.a (w.1,w.2.1)):=
    d.a_measurable.comp (measurable_fst.prodMk measurable_snd.fst)
  have hE : Measurable (fun w : ℝ×(ℝ×ℝ)=>d.eta (w.1,w.2.2)):=
    d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  have hB : Measurable (fun w : ℝ×(ℝ×ℝ)=>d.b (w.1,w.2.2)):=
    d.b_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  have hF : Measurable (d.wholeSpaceCompletedFlux C.density):=
    (d.ell_measurable.exp.mul C.measurable).div
      (H.core.conditional_measurable.comp (measurable_fst.prodMk measurable_snd.fst))
  fin_cases i
  · exact hA.mul hF
  · exact ((d.rho_measurable.mul hE).mul hA.sqrt).mul (hF.sqrt.mul C.measurable.sqrt)
  · exact (hE.pow_const 2).mul C.measurable
  · exact hB.mul C.measurable

/-- The actual original LSV law admits smooth spatial, AC temporal tests.
The time identity is proved from its bounded spatial weak equation, with
all Fubini operations justified by the already constructed L¹ fluxes. -/
theorem law_equation_AC_within (R : ℝ) (hR : R∈Icc 0 d.T) (Φ : SpatialACFluxTest R) :
    (∫z,Φ.test (R,z) ∂(C.law R : Measure (ℝ×ℝ)))=
      (∫z,Φ.test (0,z) ∂(μ₀ : Measure (ℝ×ℝ)))+
      (∫s in 0..R,∫z,Φ.rate (s,z) ∂(C.law s : Measure (ℝ×ℝ)))+
      ∫s in 0..R,Φ.generatorSource (d.wholeSpaceGeneratorFluxVector C.density) s := by
  have htime : volume.restrict (Ioc 0 R)≤compactTimeMeasure d.T:=by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le,hs.2.trans hR.2⟩
  have hi (i : Fin 4) : Integrable (d.wholeSpaceGeneratorFluxVector C.density i)
      ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ))):=
    ((C.centered_generatorFluxes_tendsto H i).1).mono_measure (Measure.prod_mono htime le_rfl)
  have heq (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (B : ℝ) (hB : 0≤B)
      (hb : ∀i z,|spatialTestJet φ i z|≤B) (t : ℝ) (ht : t∈Icc 0 R) :
      (∫z,φ z ∂(C.law t : Measure (ℝ×ℝ)))=(∫z,φ z ∂(C.law 0 : Measure (ℝ×ℝ)))+
        ∫s in 0..t,∫z,spatialFluxGeneratorPairing (d.wholeSpaceGeneratorFluxVector C.density) φ (s,z):=by
    rw [C.initial]
    have hh:=C.law_equation_bounded H φ hφ B hB hb t ⟨ht.1,ht.2.trans hR.2⟩
    rw [hh]
    congr 1
    simp_rw [←d.wholeSpaceWeakGeneratorKernel_one]
    change (∫s in 0..t,∫z,d.wholeSpaceGenerator C.density φ (s,z) ∂(C.law s : Measure (ℝ×ℝ)))=
      ∫s in 0..t,C.generatorMoment φ s
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    apply ((C.generatorMoment_eq_law H φ).symm).filter_mono
    apply ae_mono
    change volume.restrict (Ioc 0 t)≤volume.restrict (Icc 0 d.T)
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le,hs.2.trans (ht.2.trans hR.2)⟩
  have hh:=spatial_flux_AC_equation R hR.1 C.law C.continuous
    (d.wholeSpaceGeneratorFluxVector C.density) (C.generatorFluxVector_measurable H) hi heq Φ
  simpa only [C.initial] using hh

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
