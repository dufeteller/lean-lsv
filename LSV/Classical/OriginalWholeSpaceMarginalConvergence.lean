import LSV.Classical.OriginalWholeSpaceWeightedProducts
import LSV.FactorMarginalStrongLimit

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Literal factor integral on the common physical space-time cylinder. -/
def wholeSpaceFactorIntegral (f : ℝ×(ℝ×ℝ)→ℝ) (tx : ℝ×ℝ) : ℝ :=
  ∫ y,f (tx.1,(tx.2,y)) ∂volume

theorem wholeSpaceFactorIntegral_integrable (T : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ)
    (hf : Integrable f ((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ)))) :
    Integrable (wholeSpaceFactorIntegral f) ((compactTimeMeasure T).prod volume) :=
  ((measurePreserving_prodAssoc (compactTimeMeasure T) (volume : Measure ℝ)
    (volume : Measure ℝ)).integrable_comp_of_integrable hf).integral_prod_left

namespace OriginalLSVCoefficientValues

/-- The actual marginal and variance moment of the common density converge
strongly in time-price L1. These are literal integrals in the factor,
including on zero marginal sections; no target marginal or conditional
moment is assumed in this statement. -/
theorem periodicEntropyFamily_marginal_moment_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hpt : Tendsto (fun n=>∫ w,
      |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)) :
    Integrable (wholeSpaceFactorIntegral p) ((compactTimeMeasure d.T).prod volume) ∧
    Integrable (wholeSpaceFactorIntegral (fun w=>Real.exp (d.ell w)*p w))
      ((compactTimeMeasure d.T).prod volume) ∧
    Tendsto (fun n=>∫ tx,
      |wholeSpaceFactorIntegral (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n)) tx-
        wholeSpaceFactorIntegral p tx|
      ∂((compactTimeMeasure d.T).prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ tx,
      |wholeSpaceFactorIntegral (fun w=>originalVarianceApproximation d.T (σ n) d.ell w*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w) tx-
        wholeSpaceFactorIntegral (fun w=>Real.exp (d.ell w)*p w) tx|
      ∂((compactTimeMeasure d.T).prod volume)) atTop (𝓝 0) := by
  have hw := d.periodicEntropyFamily_weighted_products_tendsto hT lam hlam μ₀ hi₀ σ hσ p hp hpt 0 1
  have hid (n : ℕ) (w : ℝ×(ℝ×ℝ)) := (d.centeredPrimitiveWeight_identification n w).1
  change Integrable (fun w=>(d.primitiveWeight 0 w)^1*p w) _ ∧ _ at hw
  simp only [pow_one,hid] at hw
  change Integrable (fun w=>Real.exp (d.ell w)*p w) _ ∧ _ at hw
  refine ⟨wholeSpaceFactorIntegral_integrable d.T p hp,
    wholeSpaceFactorIntegral_integrable d.T _ hw.1,?_,?_⟩
  · exact factor_marginal_L1_tendsto (compactTimeMeasure d.T) volume volume
      (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n)) p
      (fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ (σ n)) hp hpt
  · exact factor_marginal_L1_tendsto (compactTimeMeasure d.T) volume volume
      (fun n w=>originalVarianceApproximation d.T (σ n) d.ell w*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w)
      (fun w=>Real.exp (d.ell w)*p w) hw.2.1 hw.1 hw.2.2

end OriginalLSVCoefficientValues
end
end LSV
