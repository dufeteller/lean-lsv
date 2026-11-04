import LSV.Classical.OriginalCenteredCoefficientConvergence
import LSV.Classical.OriginalWholeSpaceDensity
import LSV.StrongWeightedProducts

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Unbounded weighted products converge along the already selected strong
density subsequence. The moments and coefficient convergence are derived
from the original data; no further subsequence is chosen. Natural powers
include the inverse-square diffusion weight needed for weak derivatives. -/
theorem periodicEntropyFamily_weighted_products_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hpt : Tendsto (fun n=>∫ w,
      |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0))
    (i : Fin 4) (k : ℕ) :
    Integrable (fun w=>(d.primitiveWeight i w)^k*p w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    (∀ n,Integrable (fun w=>(d.centeredPrimitiveWeight i (σ n) w)^k*
      d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) ∧
    Tendsto (fun n=>∫ w,
      |(d.centeredPrimitiveWeight i (σ n) w)^k*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-
        (d.primitiveWeight i w)^k*p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) := by
  obtain ⟨C,-,hm⟩ := d.periodicEntropyFamily_centered_coefficient_moments
    hT lam hlam μ₀ hi₀ i ((2*k:ℕ):ℝ) (by positivity)
  apply weighted_products_from_strong_L1
    (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n))
    (fun n w=>(d.centeredPrimitiveWeight i (σ n) w)^k) p
    (fun w=>(d.primitiveWeight i w)^k) 2 C (by norm_num)
    (fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ (σ n)) hp
    (fun n=>(d.centeredPrimitiveWeight_measurable hT lam hlam.le μ₀ i (σ n)).pow_const k
      |>.aestronglyMeasurable)
    ((d.primitiveWeight_measurable i).pow_const k).aestronglyMeasurable
    (fun n=>d.periodicEntropyFamilyDensity_nonnegative hT lam hlam.le μ₀ (σ n))
    ((d.centeredPrimitiveWeight_ae_tendsto i).mono
      (fun w hw=>(hw.comp hσ.tendsto_atTop).pow k))
    _ _ hpt
  · intro n
    simpa only [Real.rpow_two,Real.rpow_natCast,abs_pow,←pow_mul,Nat.mul_comm] using (hm (σ n)).1
  · intro n
    simpa only [Real.rpow_two,Real.rpow_natCast,abs_pow,←pow_mul,Nat.mul_comm] using (hm (σ n)).2

/-- One common density and one common subsequence carry all the primitive
unbounded products. In particular this constructs strong convergence of
V_n p_n and b_n p_n from the original hypotheses, without assuming either
product bounded and without strengthening initial price moments. -/
theorem original_whole_space_weighted_density_subsequence
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ p : ℝ×(ℝ×ℝ)→ℝ,
      Measurable p ∧ (∀ w,0≤p w) ∧
      Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∀ᵐ t ∂compactTimeMeasure d.T,(∫ z,p (t,z) ∂volume)=1) ∧
      Tendsto (fun n=>∫ w,
        |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) ∧
      (∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
        Tendsto (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w)
          atTop (𝓝 (p w))) ∧
      ∀ (i : Fin 4) (k : ℕ),
        Integrable (fun w=>(d.primitiveWeight i w)^k*p w)
          ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
        (∀ n,Integrable (fun w=>(d.centeredPrimitiveWeight i (σ n) w)^k*
          d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w)
          ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) ∧
        Tendsto (fun n=>∫ w,
          |(d.centeredPrimitiveWeight i (σ n) w)^k*
            d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-
            (d.primitiveWeight i w)^k*p w|
          ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,p,hpm,hp0,hpi,hp1,hpt,hpa⟩ :=
    d.original_whole_space_density_subsequence hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec
  exact ⟨σ,hσ,p,hpm,hp0,hpi,hp1,hpt,hpa,fun i k=>
    d.periodicEntropyFamily_weighted_products_tendsto hT lam hlam μ₀ hi₀ σ hσ p hpi hpt i k⟩

end OriginalLSVCoefficientValues
end
end LSV
