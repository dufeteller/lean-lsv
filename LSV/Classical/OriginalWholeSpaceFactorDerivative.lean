import LSV.Classical.OriginalCenteredFactorEnergy
import LSV.WeightedDerivativeStrongLimit
import LSV.L1StrongMeasureRestriction

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A genuine whole-space weak factor derivative of the SAME selected
strong density limit. Its perspective energy is obtained from the original
entropy budget, not postulated. The limit density and subsequence may be
any ones supplied by the constructed strong approximation. -/
theorem periodicEntropyFamily_limit_factor_derivative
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
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hp0 : ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),0≤p w)
    (hpt : Tendsto (fun n=>∫ w,
      |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T) :
    let μ:=(volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
    ∃ B : ℝ,0≤B ∧ ∃ Dy : ℝ×(ℝ×ℝ)→ℝ,
      Integrable Dy μ ∧ Integrable (fun w=>(d.eta (w.1,w.2.2))^2*(Dy w)^2/p w) μ ∧
      (∀ φ : smoothCompactSpaceTimeTests,(∫ w,Dy w*φ w ∂μ)=
        -(∫ w,p w*spaceTimeTestSpatialDerivative (0,1) φ w ∂μ)) ∧
      (∀ w,p w=0→Dy w=0) ∧
      (∫ w,(d.eta (w.1,w.2.2))^2*(Dy w)^2/p w ∂μ)≤B := by
  intro μ
  let ν:=(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  let pn:=fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n)
  let Dn:=fun n=>d.periodicEntropyFamilyFactorDerivative hT lam hlam.le μ₀ (σ n)
  let cn:=fun n w=>(d.centeredPrimitiveWeight 2 (σ n) w)^2*pn n w
  let c:=fun w=>(d.primitiveWeight 2 w)^2*p w
  have hsub : Icc δ d.T⊆Icc 0 d.T:=fun t ht=>⟨hδ.le.trans ht.1,ht.2⟩
  have hμ : μ≤ν:=Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hpμ:=hp.mono_measure hμ
  have hpn : ∀ n,Integrable (pn n) ν:=fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ (σ n)
  obtain ⟨hci,hcni,hct⟩:=d.periodicEntropyFamily_weighted_products_tendsto hT lam hlam μ₀ hi₀ σ hσ p hp hpt 2 2
  obtain ⟨B,hB,hen⟩:=d.periodicEntropyFamily_uniform_centered_factor_energy
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec δ hδ hδT
  have hc0 : ∀ᵐ w ∂μ,0≤c w:=by
    filter_upwards [hp0.filter_mono (ae_mono hμ)] with w hw
    exact mul_nonneg (sq_nonneg _) hw
  have hm (φ : smoothCompactSpaceTimeTests) : AEStronglyMeasurable (spaceTimeTestValue φ) μ:=
    φ.property.1.continuous.measurable.aestronglyMeasurable
  have hdm (φ : smoothCompactSpaceTimeTests) :
      AEStronglyMeasurable (spaceTimeTestSpatialDerivative (0,1) φ) μ:=
    (spaceTimeTestSpatialDerivative_smooth (0,1) φ).continuous.measurable.aestronglyMeasurable
  have htb (φ : smoothCompactSpaceTimeTests) : ∃ C,∀ᵐ w ∂μ,|spaceTimeTestValue φ w|≤C:=by
    obtain ⟨C,hC⟩:=φ.property.2.exists_bound_of_continuous φ.property.1.continuous
    refine ⟨C,ae_of_all _ (fun w=>?_)⟩
    change |φ w|≤C
    simpa only [Real.norm_eq_abs] using hC w
  have htdb (φ : smoothCompactSpaceTimeTests) : ∃ C,∀ᵐ w ∂μ,|spaceTimeTestSpatialDerivative (0,1) φ w|≤C:=by
    obtain ⟨C,hC⟩:=(spaceTimeTestSpatialDerivative_compact (0,1) φ).exists_bound_of_continuous
      (spaceTimeTestSpatialDerivative_smooth (0,1) φ).continuous
    exact ⟨C,ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hC w)⟩
  have hw (φ : smoothCompactSpaceTimeTests) : ∀ᶠ n in atTop,
      (∫ w,Dn n w*spaceTimeTestValue φ w ∂μ)=
        -(∫ w,pn n w*spaceTimeTestSpatialDerivative (0,1) φ w ∂μ):=
    hσ.tendsto_atTop.eventually (d.periodicEntropyFamily_factor_test_eventually hT lam hlam.le μ₀ δ hδ φ)
  obtain ⟨Dy,hDy,hE,hweak,hzero,hbudget⟩:=weighted_derivative_of_strong_limit pn cn Dn p c
    spaceTimeTestValue (spaceTimeTestSpatialDerivative (0,1))
    (fun n=>(hpn n).mono_measure hμ) (fun n=>(hcni n).mono_measure hμ)
    (fun n=>(hen (σ n)).1) hpμ (hci.mono_measure hμ) hc0
    (fun n=>(hen (σ n)).2.2.1)
    (fun n=>ae_of_all _ (hen (σ n)).2.2.2.1)
    (fun n=>(hen (σ n)).2.2.2.2.1) B
    (Eventually.of_forall (fun n=>(hen (σ n)).2.2.2.2.2)) hm hdm htb htdb hw
    (strong_L1_tendsto_mono_measure hμ pn p hpn hp hpt)
    (strong_L1_tendsto_mono_measure hμ cn c hcni hci hct)
  have hc (w : ℝ×(ℝ×ℝ)) : c w=(d.eta (w.1,w.2.2))⁻¹^2*p w:=rfl
  have he (w : ℝ×(ℝ×ℝ)) : (Dy w)^2/c w=(d.eta (w.1,w.2.2))^2*(Dy w)^2/p w:=by
    rw [hc,div_mul_eq_div_div,inv_pow,div_inv_eq_mul]
    ring
  refine ⟨B,hB,Dy,hDy,?_,hweak,?_,?_⟩
  · simpa only [he] using hE
  · intro w hw
    apply hzero w
    simp only [hc,hw,mul_zero]
  · simpa only [he] using hbudget

end OriginalLSVCoefficientValues
end
end LSV
