import LSV.SpatialGaussianTestConvolution
import LSV.SpatialGaussianWeightedPairing
import LSV.SpatialCutoffPairingConvergence

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

theorem spatialGaussianKernel_neg (A : ℝ) (z : ℝ×ℝ) :
    spatialGaussianKernel A (-z)=spatialGaussianKernel A z := by
  simp only [spatialGaussianKernel,gaussianHeatKernel,Prod.fst_neg,Prod.snd_neg,neg_sq]

theorem spatialGaussianTest_reflected (A : ℝ) (φ : ℝ×ℝ→ℝ) (y : ℝ×ℝ) :
    spatialGaussianTest A φ y=∫z,spatialGaussianKernel A (z-y)*φ z := by
  change (spatialGaussianKernel A ⋆[lsmul ℝ ℝ,volume] φ) y=_
  rw [convolution_lsmul_swap]
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>by
    change spatialGaussianKernel A (y-z)*φ z=spatialGaussianKernel A (z-y)*φ z
    rw [show y-z= -(z-y) by abel,spatialGaussianKernel_neg])

/-- Gaussian convolution is self-adjoint against any signed integrable
coefficient-law measure. The right side is the actual convolution test. -/
theorem spatialGaussianTest_law_pairing
    (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (hA : 0<A)
    (f : ℝ×ℝ→ℝ) (hfm : Measurable f) (hfi : Integrable f (μ : Measure (ℝ×ℝ)))
    (φ : ℝ×ℝ→ℝ) (hφm : Measurable φ) (B : ℝ) (hb : ∀z,‖φ z‖≤B) :
    Integrable (fun z=>φ z*spatialGaussianLawWeight μ A f z) volume ∧
    Integrable (fun y=>spatialGaussianTest A φ y*f y) (μ : Measure (ℝ×ℝ)) ∧
    (∫z,φ z*spatialGaussianLawWeight μ A f z)=
      ∫y,spatialGaussianTest A φ y*f y ∂(μ : Measure (ℝ×ℝ)) := by
  have hh:=spatialGaussianLawWeight_test_pairing μ A hA f hfm hfi φ hφm B hb
  simp_rw [←spatialGaussianTest_reflected] at hh
  refine ⟨hh.1,?_,?_⟩
  · exact hh.2.1.congr (ae_of_all _ (fun y=>mul_comm _ _))
  · exact hh.2.2.trans (integral_congr_ae (ae_of_all _ (fun y=>mul_comm _ _)))

theorem spatialGaussianTest_sub (A : ℝ) (hA : 0<A) (φ ψ : ℝ×ℝ→ℝ)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (z : ℝ×ℝ) :
    spatialGaussianTest A (fun y=>φ y-ψ y) z=
      spatialGaussianTest A φ z-spatialGaussianTest A ψ z := by
  have hiφ:=hcφ.convolutionExists_right (μ:=volume) (lsmul ℝ ℝ)
    (spatialGaussianKernel_integrable_mass A hA).1.locallyIntegrable hφ z
  have hiψ:=hcψ.convolutionExists_right (μ:=volume) (lsmul ℝ ℝ)
    (spatialGaussianKernel_integrable_mass A hA).1.locallyIntegrable hψ z
  change Integrable (fun y=>spatialGaussianKernel A y*φ (z-y)) volume at hiφ
  change Integrable (fun y=>spatialGaussianKernel A y*ψ (z-y)) volume at hiψ
  change (∫y,spatialGaussianKernel A y*(φ (z-y)-ψ (z-y)))=_
  simp_rw [mul_sub]
  exact integral_sub hiφ hiψ

theorem spatialGaussianTest_add (A : ℝ) (hA : 0<A) (φ ψ : ℝ×ℝ→ℝ)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (z : ℝ×ℝ) :
    spatialGaussianTest A (fun y=>φ y+ψ y) z=
      spatialGaussianTest A φ z+spatialGaussianTest A ψ z := by
  have hiφ:=hcφ.convolutionExists_right (μ:=volume) (lsmul ℝ ℝ)
    (spatialGaussianKernel_integrable_mass A hA).1.locallyIntegrable hφ z
  have hiψ:=hcψ.convolutionExists_right (μ:=volume) (lsmul ℝ ℝ)
    (spatialGaussianKernel_integrable_mass A hA).1.locallyIntegrable hψ z
  change Integrable (fun y=>spatialGaussianKernel A y*φ (z-y)) volume at hiφ
  change Integrable (fun y=>spatialGaussianKernel A y*ψ (z-y)) volume at hiψ
  change (∫y,spatialGaussianKernel A y*(φ (z-y)+ψ (z-y)))=_
  simp_rw [mul_add]
  exact integral_add hiφ hiψ

theorem spatialGaussianDensity_test_pairing
    (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫z,φ z*spatialGaussianLawDensity μ A z)=
      ∫y,spatialGaussianTest A φ y ∂(μ : Measure (ℝ×ℝ)) := by
  obtain ⟨B,hB⟩:=hφ.bounded_above_of_compact_support hc
  have hh:=spatialGaussianTest_law_pairing μ A hA (fun _=>1)
    measurable_const (integrable_const 1) φ hφ.measurable B hB
  simpa only [spatialGaussianLawDensity,mul_one] using hh.2.2

theorem spatialGaussianTest_div (A : ℝ) (φ : ℝ×ℝ→ℝ) (c : ℝ) (z : ℝ×ℝ) :
    spatialGaussianTest A (fun y=>φ y/c) z=spatialGaussianTest A φ z/c := by
  change (∫y,spatialGaussianKernel A y*(φ (z-y)/c) ∂volume)=
    (∫y,spatialGaussianKernel A y*φ (z-y) ∂volume)/c
  simpa only [mul_div_assoc] using (integral_div (μ:=volume) c (fun y=>spatialGaussianKernel A y*φ (z-y)))

/-- The four LSV generator test components commute with convolution,
including the price drift with its original minus sign. -/
theorem spatialGaussianTest_generatorJet (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 4) :
    spatialGeneratorJet (spatialGaussianTest A φ) i=
      spatialGaussianTest A (spatialGeneratorJet φ i) := by
  have hj:=spatialGaussianTest_jet A hA φ hφ hc
  fin_cases i
  · funext z
    change (spatialTestJet (spatialGaussianTest A φ) 3 z-
      spatialTestJet (spatialGaussianTest A φ) 1 z)/2=_
    rw [hj 3,hj 1]
    change _=spatialGaussianTest A (fun y=>(spatialTestJet φ 3 y-spatialTestJet φ 1 y)/2) z
    rw [spatialGaussianTest_div,spatialGaussianTest_sub A hA _ _
      (spatialTestJet_smooth φ hφ 3).continuous (spatialTestJet_compact φ hc 3)
      (spatialTestJet_smooth φ hφ 1).continuous (spatialTestJet_compact φ hc 1)]
  · exact hj 4
  · funext z
    change spatialTestJet (spatialGaussianTest A φ) 5 z/2=_
    rw [hj 5]
    exact (spatialGaussianTest_div A (spatialTestJet φ 5) 2 z).symm
  · exact hj 2

/-- Compact support of all four generator test components. -/
theorem spatialGeneratorJet_compact (φ : ℝ×ℝ→ℝ) (hc : HasCompactSupport φ)
    (i : Fin 4) : HasCompactSupport (spatialGeneratorJet φ i) := by
  fin_cases i
  · change HasCompactSupport (fun z=>(spatialTestJet φ 3 z-spatialTestJet φ 1 z)/2)
    apply ((spatialTestJet_compact φ hc 3).sub (spatialTestJet_compact φ hc 1)).mono
    intro z hz
    change (spatialTestJet φ 3 z-spatialTestJet φ 1 z)/2≠0 at hz
    change spatialTestJet φ 3 z-spatialTestJet φ 1 z≠0
    intro he
    exact hz (by rw [he,zero_div])
  · exact spatialTestJet_compact φ hc 4
  · change HasCompactSupport (fun z=>spatialTestJet φ 5 z/2)
    apply (spatialTestJet_compact φ hc 5).mono
    intro z hz
    change spatialTestJet φ 5 z/2≠0 at hz
    change spatialTestJet φ 5 z≠0
    intro he
    exact hz (by rw [he,zero_div])
  · exact spatialTestJet_compact φ hc 2

end
end LSV
