import LSV.Classical.ActualWeakPriceRootEstimate
import LSV.Classical.OriginalConditionalMomentBudgets
import LSV.OriginalConstructedScalarScores

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The exact inverse-factor moment needed at every nonendpoint root
exponent is bounded before choosing the torus or the weak density. -/
theorem classical_actual_uniform_root_factor_moment (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (rExp : ℝ) (hr : 1<rExp) (hr2 : rExp<2) :
    ∃ Q : ℝ,0≤Q ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ L : S.StrongDensityLimit,
      ∀ r : S.DissipationRepresentative L,
      ∀ᵐ t ∂activeTimeMeasure d.T,0≤r.factorRootInverseMoment rExp t ∧
        r.factorRootInverseMoment rExp t≤Q := by
  have hβ := (root_exponent_parameters rExp hr hr2).2.2.le
  obtain ⟨Q,hQ,hbudget⟩ := d.classical_actual_primitive_weight_moments_timewise
    hT lam hlam μ₀ hi₀ 2 (2*(rExp/(2-rExp))) (by positivity)
  refine ⟨Q,hQ,?_⟩
  intro n
  dsimp only
  intro S L r
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  have he : compactTimeMeasure d.T=activeTimeMeasure d.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
  have hb := hbudget n S L
  rw [he] at hb
  have hw (w : ℝ × (ℝ × ℝ)) :
      |d.classicalPrimitiveWeight 2 n w|^(2*(rExp/(2-rExp)))=
        (g.timeEta (w.1,w.2.2))^(-2*(rExp/(2-rExp))) := by
    change |(g.timeEta (w.1,w.2.2))⁻¹|^_= _
    rw [abs_of_pos (inv_pos.mpr (show 0<g.timeEta (w.1,w.2.2) from (g.coeff w.1).peta w.2.2)),← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  filter_upwards [hb,Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1]
    with t ht hp
  refine ⟨integral_nonneg_of_ae (hp.mono (fun z hz=>mul_nonneg hz
    (Real.rpow_nonneg ((g.coeff t).peta z.2).le _))),?_⟩
  simpa only [ClassicalSelectedFiniteDensitySequence.DissipationRepresentative.factorRootInverseMoment,hw]
    using ht.2

/-- Only the inverse calibrated-weight moment is required in the price
root estimate. No separate supremum of the conditional variance is used. -/
theorem classical_actual_uniform_root_price_moment (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (rExp : ℝ) (hr : 1<rExp) (hr2 : rExp<2) :
    ∃ Q : ℝ,0≤Q ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂activeTimeMeasure d.T,0≤S.priceRootInverseMoment L rExp t ∧
        S.priceRootInverseMoment L rExp t≤Q := by
  obtain ⟨Q,hQ,hbudget⟩ := d.classical_actual_uniform_conditional_budgets
    hT lam hlam μ₀ hi₀ (rExp/(2-rExp)) 2 2 (root_exponent_parameters rExp hr hr2).2.2.le
      (by norm_num [Real.holderConjugate_iff])
  refine ⟨Q,hQ,?_⟩
  intro n
  dsimp only
  intro S L
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  filter_upwards [hbudget n S L,S.actualPriceWeight_positive hg L,
    Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1] with t ht hW hp
  refine ⟨integral_nonneg_of_ae ((hp.and hW).mono (fun z hz=>
    mul_nonneg hz.1 (Real.rpow_nonneg hz.2.le _))),?_⟩
  have hh:=ht.2.2.2.1
  change (∫ z,((S.actualPriceWeight L (t,z))⁻¹)^(rExp/(2-rExp))*L.density (t,z)
    ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤Q at hh
  simpa only [ClassicalSelectedFiniteDensitySequence.priceRootInverseMoment,
    Real.rpow_neg_eq_inv_rpow,mul_comm] using hh

/-- A uniform bound on the actual scalar-score source on every positive
interval. The full real order r is available, without initial score data. -/
theorem classical_actual_uniform_root_score (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (K rExp : ℝ) (hK : 0≤K) (hr : 0<rExp)
    (D DD : ℝ × ℝ→ℝ) (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (δ : ℝ) (hδ : 0<δ) :
    ∃ J : ℝ,0≤J ∧ ∀ n lam hlam μ₀,
      let g:=d.classicalScalarCurve hT n lam hlam μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ t∈Ioc δ d.T,
        S.scalarScorePowerMoment rExp t≤J := by
  obtain ⟨C,hC,hscore⟩ := d.scalarClassicalDensity_uniform_scores hT K rExp hK hr
    D DD hDm hDDm hb hsec
  refine ⟨C*(1+(1/δ)^(rExp/2)),by positivity,?_⟩
  intro n lam hlam μ₀
  dsimp only
  intro S t ht
  have hh := hscore n lam hlam μ₀ t ⟨hδ.trans ht.1,ht.2⟩
  change S.scalarScorePowerMoment rExp t≤C*(1+(1/t)^(rExp/2)) at hh
  have ht0 : 0<t := hδ.trans ht.1
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hδ ht.1.le) (by positivity)) 1) hC.le)

end OriginalLSVCoefficientValues
end
end LSV
