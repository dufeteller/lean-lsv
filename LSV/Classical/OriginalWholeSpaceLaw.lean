import LSV.Classical.OriginalGlobalOccupation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- One density, one continuous law curve and one subsequence. All
identifications use these same objects. No weak PDE is asserted here. -/
structure WholeSpaceDensityCurve (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ)) where
  subsequence : ℕ→ℕ
  strictMono : StrictMono subsequence
  density : ℝ×(ℝ×ℝ)→ℝ
  measurable : Measurable density
  nonnegative : ∀ w,0≤density w
  integrable : Integrable density ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  unit_slices : ∀ᵐ t ∂compactTimeMeasure d.T,(∫ z,density (t,z) ∂volume)=1
  strong_density : Tendsto (fun n=>∫ w,
    |d.periodicEntropyFamilyDensity hT lam hlam μ₀ (subsequence n) w-density w|
    ∂((compactTimeMeasure d.T).prod volume)) atTop (𝓝 0)
  ae_density : ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
    Tendsto (fun n=>d.periodicEntropyFamilyDensity hT lam hlam μ₀ (subsequence n) w)
      atTop (𝓝 (density w))
  law : ℝ→ProbabilityMeasure (ℝ×ℝ)
  continuous : Continuous law
  initial : law 0=μ₀
  law_limit : ∀ f : (ℝ×ℝ)→ᵇℝ,TendstoUniformly
    (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x
      ∂(d.periodicEntropyFamilyLaw hT lam hlam μ₀ (subsequence n) t : Measure (ℝ×ℝ)))
    (fun t=>∫ x,f x ∂(law t : Measure (ℝ×ℝ))) atTop
  density_slices : ∀ᵐ t ∂compactTimeMeasure d.T,(law t : Measure (ℝ×ℝ))=
    volume.withDensity (fun z=>ENNReal.ofReal (density (t,z)))
  occupation : (compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel law continuous=
    ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (density w))

/-- Construct the complete common density/curve package from original
coefficients. The only initial moment is the stated Gaussian FACTOR moment;
no price moment, solution, law curve or convergence is assumed. -/
theorem original_whole_space_density_curve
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
    Nonempty (d.WholeSpaceDensityCurve hT lam hlam.le μ₀) := by
  obtain ⟨ζ,hζ,p,hpm,hp0,hpi,hp1,hL1,hae⟩:=d.original_whole_space_density_subsequence
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec
  obtain ⟨q,hq,σ,hσ,hq0,hqlim,hslices,hocc⟩:=
    d.periodicEntropyFamily_global_curve_for_same_density hT lam hlam μ₀ hi₀ ζ hζ p hpm hp0 hpi hL1
  exact ⟨⟨ζ∘σ,hζ.comp hσ,p,hpm,hp0,hpi,hp1,hL1.comp hσ.tendsto_atTop,
    hae.mono (fun w hw=>hw.comp hσ.tendsto_atTop),q,hq,hq0,hqlim,hslices,hocc⟩⟩

end OriginalLSVCoefficientValues
end
end LSV
