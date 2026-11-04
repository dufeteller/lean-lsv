import LSV.Classical.OriginalGeneratorMultipliers
import LSV.Classical.WholeSpaceFluxIntegrability

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def wholeSpaceCompletedFlux (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  Real.exp (d.ell w)*p w/d.wholeSpaceConditionalMoment p (w.1,w.2.1)

def wholeSpacePriceFlux (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.a (w.1,w.2.1)*d.wholeSpaceCompletedFlux p w

def wholeSpaceMixedFlux (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.rho w*d.eta (w.1,w.2.2)*Real.sqrt (d.a (w.1,w.2.1))*
    (Real.sqrt (d.wholeSpaceCompletedFlux p w)*Real.sqrt (p w))

def physicalCalibratedFlux (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) : ℝ×(ℝ×ℝ)→ℝ :=
  wholeSpaceCalibratedFlux (d.periodicEntropyFamilyDensity hT lam hlam μ₀ n)
    (originalVarianceApproximation d.T n d.ell)

def physicalPriceFlux (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.physicalPriceMultiplier n w*d.physicalCalibratedFlux hT lam hlam μ₀ n w

def physicalMixedFlux (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.physicalMixedMultiplier n w*
    (Real.sqrt (d.physicalCalibratedFlux hT lam hlam μ₀ n w)*
      Real.sqrt (d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w))

/-- Both generator flux limits use exactly the same density and
subsequence as the calibrated core. No additional extraction is made. -/
structure WholeSpaceGeneratorFluxes
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀) : Prop where
  core : WholeSpaceFluxCore C
  price_integrable : Integrable (d.wholeSpacePriceFlux C.density)
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  mixed_integrable : Integrable (d.wholeSpaceMixedFlux C.density)
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  price_approx_integrable : ∀ n,Integrable
    (d.physicalPriceFlux hT lam hlam μ₀ (C.subsequence n))
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  mixed_approx_integrable : ∀ n,Integrable
    (d.physicalMixedFlux hT lam hlam μ₀ (C.subsequence n))
    ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
  price_strong : Tendsto (fun n=>∫ w,
    |d.physicalPriceFlux hT lam hlam μ₀ (C.subsequence n) w-d.wholeSpacePriceFlux C.density w|
    ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)
  mixed_strong : Tendsto (fun n=>∫ w,
    |d.physicalMixedFlux hT lam hlam μ₀ (C.subsequence n) w-d.wholeSpaceMixedFlux C.density w|
    ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)

/-- The actual calibrated, price and mixed fluxes converge. All weight
moments and bounded multiplier convergences are derived from original data. -/
theorem WholeSpaceDensityCurve.generatorFluxes
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceFluxCore C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    WholeSpaceGeneratorFluxes C := by
  let pn:=fun n=>d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n)
  let fn:=fun n=>d.physicalCalibratedFlux hT lam hlam μ₀ (C.subsequence n)
  let f:=d.wholeSpaceCompletedFlux C.density
  have hpni (n : ℕ):=d.periodicEntropyFamilyDensity_integrable hT lam hlam μ₀ (C.subsequence n)
  have hpn0 (n : ℕ):=d.periodicEntropyFamilyDensity_nonnegative hT lam hlam μ₀ (C.subsequence n)
  have hv:=d.periodicEntropyFamily_weighted_products_tendsto hT lam hlampos μ₀ hi₀
    C.subsequence C.strictMono C.density C.integrable C.strong_density 0 1
  have hid (n : ℕ) (w : ℝ×(ℝ×ℝ)):=(d.centeredPrimitiveWeight_identification n w).1
  simp only [pow_one,hid] at hv
  have hfn (n : ℕ):=wholeSpaceCalibratedFlux_integrable_nonnegative d.T (pn n)
    (originalVarianceApproximation d.T (C.subsequence n) d.ell)
    (hpni n) (hpn0 n) (ae_of_all _ (fun _ _=>Real.exp_pos _)) (hv.2.1 n)
  have hf0 : ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),0≤f w :=
    ae_of_all _ (fun w=>div_nonneg (mul_nonneg (Real.exp_pos _).le (C.nonnegative w))
      (H.conditional_positive (w.1,w.2.1)).le)
  obtain ⟨hmi,hmni,hmt⟩:=sqrt_product_L1_tendsto fn pn f C.density
    (fun n=>(hfn n).1) hpni H.calibrated_integrable C.integrable
    (fun n=>(hfn n).2) hpn0 hf0 (ae_of_all _ C.nonnegative)
    H.calibrated_strong C.strong_density
  obtain ⟨ham,hab,hat,hrm,hrb,hrt⟩:=d.physical_generator_multipliers h K hK D DD hDm hDDm hb hsec
  have hap:=bounded_multiplier_L1 fn
    (fun n=>d.physicalPriceMultiplier (C.subsequence n)) f (fun w=>d.a (w.1,w.2.1)) d.amax
    (fun n=>(hfn n).1) H.calibrated_integrable
    (fun n=>(ham (C.subsequence n)).aestronglyMeasurable)
    (d.a_measurable.comp (measurable_fst.prodMk measurable_snd.fst)).aestronglyMeasurable
    (d.amin_pos.le.trans d.amin_le_amax)
    (fun n=>ae_of_all _ (hab (C.subsequence n)))
    (hat.mono (fun w hw=>hw.comp C.strictMono.tendsto_atTop)) H.calibrated_strong
  have hrp:=bounded_multiplier_L1
    (fun n w=>Real.sqrt (fn n w)*Real.sqrt (pn n w))
    (fun n=>d.physicalMixedMultiplier (C.subsequence n))
    (fun w=>Real.sqrt (f w)*Real.sqrt (C.density w))
    (fun w=>d.rho w*d.eta (w.1,w.2.2)*Real.sqrt (d.a (w.1,w.2.1)))
    (d.rhoStar*d.etaMax*Real.sqrt d.amax) hmni hmi
    (fun n=>(hrm (C.subsequence n)).aestronglyMeasurable)
    ((d.rho_measurable.mul (d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd))).mul
      (d.a_measurable.comp (measurable_fst.prodMk measurable_snd.fst)).sqrt).aestronglyMeasurable
    (mul_nonneg (mul_nonneg d.rhoStar_nonneg d.etaMax_pos.le) (Real.sqrt_nonneg _))
    (fun n=>ae_of_all _ (hrb (C.subsequence n)))
    (hrt.mono (fun w hw=>hw.comp C.strictMono.tendsto_atTop)) hmt
  refine ⟨H,hap.1,hrp.1,?_,?_,hap.2,hrp.2⟩
  · intro n
    exact (hfn n).1.bdd_mul (ham (C.subsequence n)).aestronglyMeasurable
      (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hab (C.subsequence n) w))
  · intro n
    exact (hmni n).bdd_mul (hrm (C.subsequence n)).aestronglyMeasurable
      (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hrb (C.subsequence n) w))

/-- One concrete density and law curve carry all four strong flux limits,
starting from the original assumptions. The weak equation is a subsequent
passage; stochastic reconstruction is not asserted here. -/
theorem original_whole_space_generator_fluxes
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
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,WholeSpaceGeneratorFluxes C := by
  obtain ⟨C,H⟩:=d.original_whole_space_flux_core hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,C.generatorFluxes H hlam hi₀ h K hK D DD hDm hDDm hb hsec⟩

end OriginalLSVCoefficientValues
end
end LSV
