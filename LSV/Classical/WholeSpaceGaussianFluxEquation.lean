import LSV.Classical.WholeSpaceGaussianFluxDuality

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Full flux-form equation for the actual regularised LSV density.
The heat contribution is derived, while the original drift is unchanged.
All objects come from the same original Fokker--Planck curve. -/
theorem timeGaussianDensity_flux_equation (H : WholeSpaceGeneratorFluxes C)
    (R : ℝ) (hR : R∈Icc 0 d.T) (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫z,φ z*C.timeGaussianDensity ε (R,z))=
      (∫z,φ z*spatialGaussianLawDensity μ₀ ε z)+
      (∫s in 0..R,∫z,(ε/2*(partialX (partialX φ) z+partialY (partialY φ) z))*
        C.timeGaussianDensity ε (s,z))+
      ∫s in 0..R,∫z,∑i : Fin 4,spatialGeneratorJet φ i z*C.timeGaussianFluxVector ε i (s,z) := by
  have hh:=C.law_equation_gaussian_test H R hR ε hε φ hφ hc
  have hRε : 0<ε*(1+R):=mul_pos hε (by linarith [hR.1])
  have heR:=spatialGaussianDensity_test_pairing (C.law R) (ε*(1+R)) hRε φ hφ.continuous hc
  have he0:=spatialGaussianDensity_test_pairing μ₀ ε hε φ hφ.continuous hc
  change (∫z,φ z*C.timeGaussianDensity ε (R,z))=_ at heR
  rw [heR,he0,hh]
  have hs : volume.restrict (Ioc 0 R)≤compactTimeMeasure d.T:=by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le,hs.2.trans hR.2⟩
  have hflux :
      (∫s in 0..R,∫z,∑i : Fin 4,spatialGeneratorJet (spatialGaussianTest (ε*(1+s)) φ) i z*
        d.wholeSpaceGeneratorFluxVector C.density i (s,z))=
      ∫s in 0..R,∫z,∑i : Fin 4,spatialGeneratorJet φ i z*C.timeGaussianFluxVector ε i (s,z) := by
    rw [intervalIntegral.integral_of_le hR.1,intervalIntegral.integral_of_le hR.1]
    apply integral_congr_ae
    filter_upwards [(C.gaussian_generator_source_duality H φ hφ hc).filter_mono (ae_mono hs),
      ae_restrict_mem measurableSet_Ioc] with s he ht
    exact he (ε*(1+s)) (mul_pos hε (by linarith [ht.1]))
  rw [hflux]
  congr 2
  rw [intervalIntegral.integral_of_le hR.1,intervalIntegral.integral_of_le hR.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ht
  have hA : 0<ε*(1+s):=mul_pos hε (by linarith [ht.1])
  have hxx:=(smooth_partialX _ (smooth_partialX _ hφ)).continuous
  have hyy:=(smooth_partialY _ (smooth_partialY _ hφ)).continuous
  have hcxx:=spatialTestJet_compact φ hc 3
  have hcyy:=spatialTestJet_compact φ hc 5
  have he:=spatialGaussianDensity_test_pairing (C.law s) (ε*(1+s)) hA
    (fun z=>partialX (partialX φ) z+partialY (partialY φ) z)
    (hxx.add hyy) (hcxx.add hcyy)
  simp_rw [spatialGaussianTest_add _ hA _ _ hxx hcxx hyy hcyy] at he
  change (∫z,ε/2*(spatialGaussianTest (ε*(1+s)) (partialX (partialX φ)) z+
      spatialGaussianTest (ε*(1+s)) (partialY (partialY φ)) z) ∂(C.law s : Measure (ℝ×ℝ)))=
    ∫z,(ε/2*(partialX (partialX φ) z+partialY (partialY φ) z))*
      spatialGaussianLawDensity (C.law s) (ε*(1+s)) z
  simp_rw [mul_assoc]
  rw [integral_const_mul,integral_const_mul,he]

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
