import LSV.Classical.OriginalWholeSpacePriceDerivative
import LSV.Classical.OriginalPriceWeightPowers
import LSV.Classical.OriginalWholeSpacePriceWeightMoments
import LSV.Classical.OriginalWholeSpacePriceWeightPositive
import LSV.SpaceTimeWeightedRootChain
import LSV.RealWeightMomentInterpolation

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- All nonendpoint price root derivatives of the same whole-space
limit, with one raw derivative chosen before the exponent. The original
G0 moment assumptions supply each exact inverse-weight moment. The auxiliary perspective multiplier is controlled by the original
G0 moments; no finite-budget or Heston extension is claimed here. -/
theorem WholeSpaceDensityCurve.price_roots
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
    ∃ Dx : ℝ×(ℝ×ℝ)→ℝ,Integrable Dx μ ∧
      (∀ φ : smoothCompactSpaceTimeTests,(∫ w,Dx w*φ w ∂μ)=
        -(∫ w,C.density w*spaceTimeTestSpatialDerivative (1,0) φ w ∂μ)) ∧
      ∀ r : ℝ, 1 < r → r < 2 →
        MemLp (fun w=>(C.density w)^(1/r)) (ENNReal.ofReal r) μ ∧
        MemLp (fun w=>rootGradient (1/r) (C.density w) (Dx w)) (ENNReal.ofReal r) μ ∧
        (∀ᵐ t ∂volume.restrict (Icc δ d.T),HasWeakDirectionalDerivative
          (fun z=>(C.density (t,z))^(1/r))
          (fun z=>rootGradient (1/r) (C.density (t,z)) (Dx (t,z))) (1,0)) := by
  intro μ
  let ν:=(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  let m:=wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u))
  have hsub : Icc δ d.T⊆Icc 0 d.T:=fun t ht=>⟨hδ.le.trans ht.1,ht.2⟩
  have hμ : μ≤ν:=Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hpμ:=C.integrable.mono_measure hμ
  have hp0μ : ∀ᵐ w ∂μ,0≤C.density w:=ae_of_all _ C.nonnegative
  have hmpos : ∀ᵐ w ∂μ,0<m w:=
    (C.priceWeight_positive H hlam hi₀).filter_mono (ae_mono hμ)
  obtain ⟨B,hB,Dx,hDx,hEi,hweak,hzero,hbudget⟩:=WholeSpaceDensityCurve.price_derivative
    d hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec C H δ hδ hδT
  refine ⟨Dx,hDx,hweak,?_⟩
  intro r hr hr2
  let β:=r/(2-r)
  have hβ : 1≤β:=by
    dsimp [β]
    apply (le_div_iff₀ (by linarith : 0<2-r)).mpr
    linarith
  obtain ⟨BM,hBM,hmom⟩:=d.periodicEntropyFamily_centered_price_weight_power
    hT lam hlam μ₀ hi₀ β hβ
  have happrox : ∀ n,
      Integrable (fun w=>|wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (C.subsequence n))
        (originalVarianceApproximation d.T (C.subsequence n) d.ell) w|^β*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (C.subsequence n) w) ν ∧
      (∫ w,|wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (C.subsequence n))
        (originalVarianceApproximation d.T (C.subsequence n) d.ell) w|^β*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (C.subsequence n) w ∂ν)≤BM:=by
    intro n
    have he:=d.periodicEntropyFamily_price_weight_transform hT lam hlam.le μ₀ (C.subsequence n) (fun z=>|z|^β)
    exact ⟨(hmom (C.subsequence n)).1.congr he,(integral_congr_ae he).symm.le.trans (hmom (C.subsequence n)).2⟩
  have hmomi:=(C.priceWeight_moment_bound H hlam hi₀ β BM (by linarith)
    (fun n=>(happrox n).1) (fun n=>(happrox n).2)).1.mono_measure hμ
  have hmom' : Integrable (fun w=>C.density w*((m w)⁻¹)^(-β)) μ:=by
    apply hmomi.congr
    filter_upwards [hmpos] with w hw
    rw [abs_of_pos hw,Real.rpow_neg_eq_inv_rpow,inv_inv,mul_comm]
  have hEi' : Integrable (fun w=>(m w)⁻¹*(Dx w)^2/C.density w) μ:=by
    convert hEi using 1
    ext w
    dsimp only [m]
    rw [div_mul_eq_div_div]
    ring
  have hres:=spaceTime_weighted_root_chain (volume.restrict (Icc δ d.T)) C.density Dx
    (fun w=>(m w)⁻¹) hpμ hDx hp0μ
    (hmpos.mono (fun w hw=>inv_pos.mpr hw)) (ae_of_all _ hzero)
    (1,0) hweak r hr hr2 hEi' hmom'
  exact ⟨hres.1,hres.2.1,hres.2.2.1⟩

end OriginalLSVCoefficientValues
end
end LSV
