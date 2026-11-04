import LSV.Classical.OriginalWholeSpacePriceRoots
import LSV.Classical.OriginalWholeSpaceFactorRoots

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- Global spatial Sobolev regularity at positive times, expressed through
actual weak directional derivatives. Both raw derivatives are chosen before
the exponent. All assertions concern exactly the displayed density. -/
def WholeSpaceRootRegularity (T : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ→δ<T→
    let μ:=(volume.restrict (Icc δ T)).prod (volume : Measure (ℝ×ℝ))
    ∃ Dx Dy : ℝ×(ℝ×ℝ)→ℝ,
      Integrable Dx μ ∧ Integrable Dy μ ∧
      (∀ φ : smoothCompactSpaceTimeTests,(∫ w,Dx w*φ w ∂μ)=
        -(∫ w,p w*spaceTimeTestSpatialDerivative (1,0) φ w ∂μ)) ∧
      (∀ φ : smoothCompactSpaceTimeTests,(∫ w,Dy w*φ w ∂μ)=
        -(∫ w,p w*spaceTimeTestSpatialDerivative (0,1) φ w ∂μ)) ∧
      (∀ᵐ t ∂volume.restrict (Icc δ T),
        HasWeakDirectionalDerivative (fun z=>p (t,z)) (fun z=>Dx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z=>p (t,z)) (fun z=>Dy (t,z)) (0,1)) ∧
      ∀ r : ℝ, 1 < r → r < 2 →
        MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r) μ ∧
        MemLp (fun w=>rootGradient (1/r) (p w) (Dx w)) (ENNReal.ofReal r) μ ∧
        MemLp (fun w=>rootGradient (1/r) (p w) (Dy w)) (ENNReal.ofReal r) μ ∧
        (∀ᵐ t ∂volume.restrict (Icc δ T),
          HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r))
            (fun z=>rootGradient (1/r) (p (t,z)) (Dx (t,z))) (1,0) ∧
          HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r))
            (fun z=>rootGradient (1/r) (p (t,z)) (Dy (t,z))) (0,1))

namespace OriginalLSVCoefficientValues

/-- Price and factor regularity on the same density, with the original
G0 hypotheses. Neither root gradients nor their limit identifications are
inputs. The auxiliary price weight uses higher moments available in G0;
this statement does not extend it to finite-moment classes. -/
theorem WholeSpaceDensityCurve.root_regular
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀) (H : WholeSpaceFluxCore C) :
    WholeSpaceRootRegularity d.T C.density := by
  intro δ hδ hδT μ
  obtain ⟨Dx,hDx,hwx,hrx⟩:=WholeSpaceDensityCurve.price_roots
    d hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec C H δ hδ hδT
  obtain ⟨Dy,hDy,hwy,hry⟩:=d.periodicEntropyFamily_limit_factor_roots
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec
    C.subsequence C.strictMono C.density C.integrable (ae_of_all _ C.nonnegative)
    C.strong_density δ hδ hδT
  have hsub : Icc δ d.T⊆Icc 0 d.T:=fun t ht=>⟨hδ.le.trans ht.1,ht.2⟩
  have hμ : μ≤(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)):=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hp:=C.integrable.mono_measure hμ
  have hfx:=weak_spaceTime_spatial_fibres (volume.restrict (Icc δ d.T)) C.density Dx hp hDx (1,0) hwx
  have hfy:=weak_spaceTime_spatial_fibres (volume.restrict (Icc δ d.T)) C.density Dy hp hDy (0,1) hwy
  refine ⟨Dx,Dy,hDx,hDy,hwx,hwy,?_,?_⟩
  · filter_upwards [hfx,hfy] with t hx hy
    exact ⟨⟨hx.1.locallyIntegrable,hx.2.1.locallyIntegrable,hx.2.2⟩,
      ⟨hy.1.locallyIntegrable,hy.2.1.locallyIntegrable,hy.2.2⟩⟩
  · intro r hr hr2
    obtain ⟨hp,hx,hwx⟩:=hrx r hr hr2
    obtain ⟨_,hy,hwy⟩:=hry r hr hr2
    exact ⟨hp,hx,hy,hwx.and hwy⟩

/-- Strong convergence of every root uses the same density and the same
subsequence; no further exponent-dependent extraction is made. -/
theorem WholeSpaceDensityCurve.strong_root_convergence
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (r : ℝ) (hr : 1≤r) :
    MemLp (fun w=>(C.density w)^(1/r)) (ENNReal.ofReal r)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Tendsto (fun n=>∫ w,
      |(d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w)^(1/r)-
        (C.density w)^(1/r)|^r
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) := by
  have hh:=same_density_all_root_limits ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
    (fun n=>d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n)) C.density
    (fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam μ₀ (C.subsequence n)) C.integrable
    (fun n=>d.periodicEntropyFamilyDensity_nonnegative hT lam hlam μ₀ (C.subsequence n))
    (ae_of_all _ C.nonnegative) C.strong_density r hr
  exact ⟨hh.1,hh.2.2⟩

/-- Original-assumption terminal for the real-factor G0 compactness and
root-regularity block. It constructs one curve/density/subsequence package
carrying all core flux identifications and all nonendpoint root gradients.
The nonlinear stochastic reconstruction is a separate obligation. -/
theorem original_whole_space_root_regular_density
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      WholeSpaceFluxCore C ∧ WholeSpaceRootRegularity d.T C.density := by
  obtain ⟨C,H⟩:=d.original_whole_space_flux_core hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,H,WholeSpaceDensityCurve.root_regular
    d hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec C H⟩

end OriginalLSVCoefficientValues
end
end LSV
