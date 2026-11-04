import LSV.SpatialGaussianLawJets
import LSV.ScalarScoreTimeDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Compact-test integration by parts for a genuine C1 and L1 field. -/
theorem spatialC1_directional_pairing (p : ℝ×ℝ→ℝ) (hp : ContDiff ℝ 1 p)
    (hi : Integrable p volume) (v : ℝ×ℝ)
    (hdi : Integrable (fun z=>fderiv ℝ p z v) volume)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫z,φ z*fderiv ℝ p z v)= -(∫z,fderiv ℝ φ z v*p z) := by
  obtain ⟨B,hB⟩:=hφ.continuous.bounded_above_of_compact_support hc
  have hdφ : Continuous (fun z=>fderiv ℝ φ z v):=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨D,hD⟩:=hdφ.bounded_above_of_compact_support (hc.fderiv_apply ℝ v)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi.bdd_mul hdφ.aestronglyMeasurable (ae_of_all _ hD))
    (hdi.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB))
    (hi.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hB))
    (fun z _=>hφ.differentiable (by simp) z) (fun z _=>hp.differentiable (by norm_num) z)

def spatialJetAdjointSign : Fin 6→ℝ := ![1,-1,-1,1,1,1]

/-- Twice applying genuine integration by parts identifies every adjoint
jet, including the mixed derivative. -/
theorem spatialC1Jets_pairing (p : ℝ×ℝ→ℝ)
    (hp : ∀i : Fin 6,ContDiff ℝ 1 (spatialTestJet p i))
    (hi : ∀i : Fin 6,Integrable (spatialTestJet p i) volume)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 6) :
    (∫z,φ z*spatialTestJet p i z)=
      spatialJetAdjointSign i*(∫z,spatialTestJet φ i z*p z) := by
  have hx : (∫z,φ z*partialX p z)= -(∫z,partialX φ z*p z):=
    spatialC1_directional_pairing p (hp 0) (hi 0) (1,0) (hi 1) φ hφ hc
  have hy : (∫z,φ z*partialY p z)= -(∫z,partialY φ z*p z):=
    spatialC1_directional_pairing p (hp 0) (hi 0) (0,1) (hi 2) φ hφ hc
  fin_cases i
  · simp [spatialTestJet,spatialJetAdjointSign]
  · simpa [spatialTestJet,spatialJetAdjointSign] using hx
  · simpa [spatialTestJet,spatialJetAdjointSign] using hy
  · change (∫z,φ z*partialX (partialX p) z)=1*(∫z,partialX (partialX φ) z*p z)
    have h1:=spatialC1_directional_pairing (partialX p) (hp 1) (hi 1) (1,0) (hi 3) φ hφ hc
    have h2:=spatialC1_directional_pairing p (hp 0) (hi 0) (1,0) (hi 1)
      (partialX φ) (smooth_partialX _ hφ) (hc.fderiv_apply ℝ (1,0))
    change (∫z,φ z*partialX (partialX p) z)= -(∫z,partialX φ z*partialX p z) at h1
    change (∫z,partialX φ z*partialX p z)= -(∫z,partialX (partialX φ) z*p z) at h2
    rw [h1,h2,neg_neg,one_mul]
  · change (∫z,φ z*partialY (partialX p) z)=1*(∫z,partialY (partialX φ) z*p z)
    have h1:=spatialC1_directional_pairing (partialX p) (hp 1) (hi 1) (0,1) (hi 4) φ hφ hc
    have h2:=spatialC1_directional_pairing p (hp 0) (hi 0) (1,0) (hi 1)
      (partialY φ) (smooth_partialY _ hφ) (hc.fderiv_apply ℝ (0,1))
    change (∫z,φ z*partialY (partialX p) z)= -(∫z,partialY φ z*partialX p z) at h1
    change (∫z,partialY φ z*partialX p z)= -(∫z,partialX (partialY φ) z*p z) at h2
    rw [h1,h2,neg_neg,one_mul]
    simp_rw [smooth_mixed_partials_commute φ hφ]
  · change (∫z,φ z*partialY (partialY p) z)=1*(∫z,partialY (partialY φ) z*p z)
    have h1:=spatialC1_directional_pairing (partialY p) (hp 2) (hi 2) (0,1) (hi 5) φ hφ hc
    have h2:=spatialC1_directional_pairing p (hp 0) (hi 0) (0,1) (hi 2)
      (partialY φ) (smooth_partialY _ hφ) (hc.fderiv_apply ℝ (0,1))
    change (∫z,φ z*partialY (partialY p) z)= -(∫z,partialY φ z*partialY p z) at h1
    change (∫z,partialY φ z*partialY p z)= -(∫z,partialY (partialY φ) z*p z) at h2
    rw [h1,h2,neg_neg,one_mul]

/-- All the Gaussian flux jets used above are genuinely C1. -/
theorem spatialGaussianLawWeight_jet_contDiff_one (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ×ℝ))) (i : Fin 6) :
    ContDiff ℝ 1 (spatialTestJet (spatialGaussianLawWeight μ A f) i) := by
  rw [spatialGaussianLawWeight_jet μ A hA f hfm hfi i]
  obtain ⟨B,hB,hb⟩:=spatialGaussianTensor_uniform_C1_bound A A hA
  exact spatialWeightedConvolution_contDiff_one _ _ f
    ((spatialGaussianTensor_contDiff A _ _).of_le (by simp)) hfm hfi B B
    (fun z=>(hb A ⟨le_rfl,le_rfl⟩ _ _ z).1)
    (fun z=>(hb A ⟨le_rfl,le_rfl⟩ _ _ z).2)

theorem spatialGaussianLawWeight_jet_pairing (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ×ℝ)))
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 6) :
    (∫z,φ z*spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianJet A i) f z)=
      spatialJetAdjointSign i*(∫z,spatialTestJet φ i z*spatialGaussianLawWeight μ A f z) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawWeight_jet_uniform_L1 A hA
  rw [←spatialGaussianLawWeight_jet μ A hA f hfm hfi i]
  exact spatialC1Jets_pairing _
    (spatialGaussianLawWeight_jet_contDiff_one μ A hA f hfm hfi)
    (fun i=>(hb μ A le_rfl f hfm hfi i).1) φ hφ hc i

end
end LSV
