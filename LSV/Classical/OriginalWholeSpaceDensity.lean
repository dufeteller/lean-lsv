import LSV.Classical.OriginalLocalDensityCompactness

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A single genuine whole-space strong density limit is constructed from
the original real-factor hypotheses. No compactness, density, approximating
solution, tail estimate or convergence is supplied as an input. This result
does not yet identify the global nonlinear fluxes or reconstruct an SDE. -/
theorem original_whole_space_density_subsequence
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
      Tendsto (fun n => ∫ w,
        |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) ∧
      (∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
        Tendsto (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w)
          atTop (𝓝 (p w))) :=
  d.periodicEntropyFamily_global_density_of_local_compactness hT lam hlam μ₀ hi₀
    (d.periodicEntropyFamily_local_density_totallyBounded
      hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec)

end OriginalLSVCoefficientValues
end
end LSV
