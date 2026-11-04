import LSV.Classical.OriginalCenteredPriceEnergy
import LSV.Classical.OriginalPerspectiveWeightIdentification
import LSV.WeightedDerivativeStrongLimit
import LSV.L1StrongMeasureRestriction

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A genuine whole-space weak price derivative of the SAME selected
strong density limit. Its perspective energy is obtained from the original
entropy budget, not postulated. The limit density and subsequence may be
any ones supplied by the constructed strong approximation. -/
theorem WholeSpaceDensityCurve.price_derivative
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
    (C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀) (H : WholeSpaceFluxCore C)
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T) :
    let μ:=(volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
    ∃ B : ℝ,0≤B ∧ ∃ Dx : ℝ×(ℝ×ℝ)→ℝ,
      Integrable Dx μ ∧ Integrable (fun w=>(Dx w)^2/(wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w)) μ ∧
      (∀ φ : smoothCompactSpaceTimeTests,(∫ w,Dx w*φ w ∂μ)=
        -(∫ w,C.density w*spaceTimeTestSpatialDerivative (1,0) φ w ∂μ)) ∧
      (∀ w,C.density w=0→Dx w=0) ∧
      (∫ w,(Dx w)^2/(wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w) ∂μ)≤B := by
  intro μ
  let ν:=(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  let pn:=fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (C.subsequence n)
  let Dn:=fun n=>d.periodicEntropyFamilyPriceDerivative hT lam hlam.le μ₀ (C.subsequence n)
  let cn:=fun n=>d.periodicEntropyFamilyPriceInverseDensity hT lam hlam.le μ₀ (C.subsequence n)
  let c:=fun w=>wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w
  have hsub : Icc δ d.T⊆Icc 0 d.T:=fun t ht=>⟨hδ.le.trans ht.1,ht.2⟩
  have hμ : μ≤ν:=Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hpμ:=C.integrable.mono_measure hμ
  have hpn : ∀ n,Integrable (pn n) ν:=fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ (C.subsequence n)
  obtain ⟨hci,hct'⟩:=C.priceWeight_tendsto_of_original H hlam hi₀
  have he (n : ℕ) : cn n=ᵐ[ν] (fun w=>wholeSpacePerspectiveWeight (pn n)
      (originalVarianceApproximation d.T (C.subsequence n) d.ell) w*pn n w):=
    d.periodicEntropyFamily_price_weight_transform hT lam hlam.le μ₀ (C.subsequence n) id
  obtain ⟨CQ,hCQ,hQ⟩:=d.periodicEntropyFamily_centered_price_weight_square hT lam hlam μ₀ hi₀
  have hcni : ∀ n,Integrable (cn n) ν:=by
    intro n
    have hi:=(hQ (C.subsequence n)).1
    apply ((hpn n).add hi).mono'
    · exact ((d.periodicEntropyFamily hT lam hlam.le μ₀).systems (C.subsequence n)).rawPricePerspectiveMultiplier_measurable
        (d.classicalScalarCurve_profile hT (C.subsequence n) lam hlam.le μ₀)
        ((d.periodicEntropyFamily hT lam hlam.le μ₀).limit (C.subsequence n)) |>.comp
          (measurable_fst.prodMk (measurable_snd.add measurable_const)) |>.aestronglyMeasurable.mul
            (hpn n).aestronglyMeasurable
    · filter_upwards [d.periodicEntropyFamilyDensity_nonnegative hT lam hlam.le μ₀ (C.subsequence n)] with w hw
      change ‖d.periodicEntropyFamilyPriceMultiplier hT lam hlam.le μ₀ (C.subsequence n) w*pn n w‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw]
      have hu : |d.periodicEntropyFamilyPriceMultiplier hT lam hlam.le μ₀ (C.subsequence n) w|≤
          1+|d.periodicEntropyFamilyPriceMultiplier hT lam hlam.le μ₀ (C.subsequence n) w|^(2:ℝ):=by
        rw [Real.rpow_two];nlinarith [sq_nonneg (|d.periodicEntropyFamilyPriceMultiplier hT lam hlam.le μ₀ (C.subsequence n) w|-1)]
      simpa only [Pi.add_apply,add_mul,one_mul,pn] using mul_le_mul_of_nonneg_right hu hw
  have hct : Tendsto (fun n=>∫ w,|cn n w-c w| ∂ν) atTop (𝓝 0):=by
    apply hct'.congr'
    exact Eventually.of_forall (fun n=>integral_congr_ae ((he n).mono (fun w hw=>by dsimp only;rw [hw])))
  obtain ⟨B,hB,hen⟩:=d.periodicEntropyFamily_uniform_centered_price_energy
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec δ hδ hδT
  have hc0 : ∀ᵐ w ∂μ,0≤c w:=ae_of_all _ (fun w=>by
    have hq : 0≤∫ y,C.density (w.1,(w.2.1,y)) ∂volume:=integral_nonneg (fun y=>C.nonnegative _)
    have hI : 0≤∫ y,(Real.exp (d.ell (w.1,(w.2.1,y))))⁻¹*C.density (w.1,(w.2.1,y)) ∂volume:=
      integral_nonneg (fun y=>mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (C.nonnegative _))
    change 0≤((_/_)^2*(_/_)/Real.exp (d.ell w))*C.density w
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hI hq)) (Real.exp_pos _).le) (C.nonnegative _))
  have hm (φ : smoothCompactSpaceTimeTests) : AEStronglyMeasurable (spaceTimeTestValue φ) μ:=
    φ.property.1.continuous.measurable.aestronglyMeasurable
  have hdm (φ : smoothCompactSpaceTimeTests) :
      AEStronglyMeasurable (spaceTimeTestSpatialDerivative (1,0) φ) μ:=
    (spaceTimeTestSpatialDerivative_smooth (1,0) φ).continuous.measurable.aestronglyMeasurable
  have htb (φ : smoothCompactSpaceTimeTests) : ∃ C,∀ᵐ w ∂μ,|spaceTimeTestValue φ w|≤C:=by
    obtain ⟨C,hC⟩:=φ.property.2.exists_bound_of_continuous φ.property.1.continuous
    refine ⟨C,ae_of_all _ (fun w=>?_)⟩
    change |φ w|≤C
    simpa only [Real.norm_eq_abs] using hC w
  have htdb (φ : smoothCompactSpaceTimeTests) : ∃ C,∀ᵐ w ∂μ,|spaceTimeTestSpatialDerivative (1,0) φ w|≤C:=by
    obtain ⟨C,hC⟩:=(spaceTimeTestSpatialDerivative_compact (1,0) φ).exists_bound_of_continuous
      (spaceTimeTestSpatialDerivative_smooth (1,0) φ).continuous
    exact ⟨C,ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hC w)⟩
  have hw (φ : smoothCompactSpaceTimeTests) : ∀ᶠ n in atTop,
      (∫ w,Dn n w*spaceTimeTestValue φ w ∂μ)=
        -(∫ w,pn n w*spaceTimeTestSpatialDerivative (1,0) φ w ∂μ):=
    C.strictMono.tendsto_atTop.eventually (d.periodicEntropyFamily_price_test_eventually hT lam hlam.le μ₀ δ hδ φ)
  obtain ⟨Dx,hDx,hE,hweak,hzero,hbudget⟩:=weighted_derivative_of_strong_limit pn cn Dn C.density c
    spaceTimeTestValue (spaceTimeTestSpatialDerivative (1,0))
    (fun n=>(hpn n).mono_measure hμ) (fun n=>(hcni n).mono_measure hμ)
    (fun n=>(hen (C.subsequence n)).1) hpμ (hci.mono_measure hμ) hc0
    (fun n=>(hen (C.subsequence n)).2.2.1)
    (fun n=>(hen (C.subsequence n)).2.2.2.1)
    (fun n=>(hen (C.subsequence n)).2.2.2.2.1) B
    (Eventually.of_forall (fun n=>(hen (C.subsequence n)).2.2.2.2.2)) hm hdm htb htdb hw
    (strong_L1_tendsto_mono_measure hμ pn C.density hpn C.integrable C.strong_density)
    (strong_L1_tendsto_mono_measure hμ cn c hcni hci hct)
  refine ⟨B,hB,Dx,hDx,hE,hweak,?_,hbudget⟩
  intro w hw
  apply hzero w
  simp only [c,hw,mul_zero]

end OriginalLSVCoefficientValues
end
end LSV
