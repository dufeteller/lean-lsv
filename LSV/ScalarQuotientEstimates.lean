import LSV.ConditionalVarianceMoments

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- This is the local lower bound of the PRESCRIBED scalar density q,
not of the unknown conditional moment M. The constant may depend on K. -/
def ScalarLocallyPositive (q : ℝ → ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict K, c ≤ q x

theorem scalar_div_locally_integrable
    (f q : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hqm : AEStronglyMeasurable q volume) (hq : ScalarLocallyPositive q) :
    LocallyIntegrable (fun x => f x/q x) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨c,hc,hcq⟩ := hq K hK
  have hqi : AEStronglyMeasurable (fun x => (q x)⁻¹) (volume.restrict K) := by
    have hh := ae_real_div
      (show AEStronglyMeasurable (fun _ : ℝ => (1 : ℝ)) (volume.restrict K) from aestronglyMeasurable_const)
      (hqm.restrict (s := K))
    simpa only [one_div] using hh
  have hb : ∀ᵐ x ∂volume.restrict K, ‖(q x)⁻¹‖ ≤ 1/c := by
    filter_upwards [hcq] with x hx
    have hqx : 0 < q x := hc.trans_le hx
    have hh := div_le_div_of_nonneg_left zero_le_one hc hx
    simpa only [Real.norm_eq_abs,one_div,abs_of_pos (inv_pos.mpr hqx)] using hh
  change Integrable (fun x => f x/q x) (volume.restrict K)
  simpa only [div_eq_mul_inv] using (hf.integrableOn_isCompact hK).mul_bdd hqi hb

set_option maxHeartbeats 800000 in
/-- The mixed term M*S is locally integrable from the TWO existing weighted
square estimates and the local scalar lower bound. No regularity or bound
on the unknown M is imposed. -/
theorem scalar_mixed_quotient_from_squares
    (A q S : ℝ → ℝ) (hAm : AEStronglyMeasurable A volume)
    (hqm : AEStronglyMeasurable q volume) (hSm : AEStronglyMeasurable S volume)
    (hq : ScalarLocallyPositive q)
    (hM2 : LocallyIntegrable (fun x => q x*(A x/q x)^2) volume)
    (hS2 : LocallyIntegrable (fun x => q x*(S x)^2) volume) :
    LocallyIntegrable (fun x => A x*(q x*S x)/(q x)^2) volume := by
  have hmeas : AEStronglyMeasurable (fun x => A x*(q x*S x)/(q x)^2) volume :=
    ae_real_div (hAm.mul (hqm.mul hSm)) (hqm.pow 2)
  have hsrc : LocallyIntegrable (fun x => q x*(A x/q x)^2+q x*(S x)^2) volume := hM2.add hS2
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨c,hc,hcq⟩ := hq K hK
  apply ((hsrc.integrableOn_isCompact hK).abs.const_mul (1/c)).mono' hmeas.restrict
  filter_upwards [hcq] with x hx
  have hqx : 0 < q x := hc.trans_le hx
  have hqn : q x ≠ 0 := ne_of_gt hqx
  have hform : A x*(q x*S x)/(q x)^2 = (A x/q x)*S x := by field_simp <;> ring
  have hY : |(A x/q x)*S x| ≤ (A x/q x)^2+(S x)^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|A x/q x|-|S x|),sq_abs (A x/q x),sq_abs (S x)]
  have hsource : 0 ≤ q x*(A x/q x)^2+q x*(S x)^2 := by positivity
  have hbound : |(A x/q x)*S x| ≤ (q x*(A x/q x)^2+q x*(S x)^2)/c := by
    apply (le_div_iff₀ hc).mpr
    have h1 := mul_le_mul_of_nonneg_left hY hc.le
    have h2 := mul_le_mul_of_nonneg_right hx (add_nonneg (sq_nonneg (A x/q x)) (sq_nonneg (S x)))
    nlinarith
  change |A x*(q x*S x)/(q x)^2| ≤ (1/c)*|q x*(A x/q x)^2+q x*(S x)^2|
  rw [hform,abs_of_nonneg hsource]
  simpa only [div_eq_mul_inv,mul_comm,mul_one] using hbound

/-- All q-quotient inputs of the conditional derivative are derived from
scalar positivity and the book's weighted square moments. -/
theorem scalar_conditional_quotient_estimates
    (A Ax q S : ℝ → ℝ) (hA : LocallyIntegrable A volume) (hAx : LocallyIntegrable Ax volume)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x))
    (hq0 : ∀ᵐ x ∂volume, 0 < q x) (hq : ScalarLocallyPositive q)
    (hM2 : LocallyIntegrable (fun x => q x*(A x/q x)^2) volume)
    (hS2 : LocallyIntegrable (fun x => q x*(S x)^2) volume) :
    LocallyIntegrable (fun x => (q x)⁻¹) volume ∧
      LocallyIntegrable (fun x => (q x*S x)/(q x)^2) volume ∧
      LocallyIntegrable (fun x => A x/q x) volume ∧
      LocallyIntegrable (fun x => Ax x/q x) volume ∧
      LocallyIntegrable (fun x => A x*(q x*S x)/(q x)^2) volume := by
  have hqm := hqs.1.aestronglyMeasurable
  have hSm : AEStronglyMeasurable S volume := by
    apply (ae_real_div hqs.2.1.aestronglyMeasurable hqm).congr
    filter_upwards [hq0] with x hx
    change (q x*S x)/q x=S x
    field_simp
  have hi := scalar_div_locally_integrable (fun _ => 1) q (locallyIntegrable_const (1 : ℝ)) hqm hq
  have h1 := scalar_div_locally_integrable (fun x => q x*S x) q hqs.2.1 hqm hq
  have h2 := scalar_div_locally_integrable (fun x => (q x*S x)/q x) q h1 hqm hq
  have h2' : LocallyIntegrable (fun x => (q x*S x)/(q x)^2) volume := by
    simpa only [div_div,pow_two] using h2
  exact ⟨by simpa only [one_div] using hi,h2',
    scalar_div_locally_integrable A q hA hqm hq,
    scalar_div_locally_integrable Ax q hAx hqm hq,
    scalar_mixed_quotient_from_squares A q S hA.aestronglyMeasurable hqm hSm hq hM2 hS2⟩

/-- Actual conditional differentiation using only primitive V²p and scalar
score-square budgets. The former independent local integrability premises
for the quotients are all DISCHARGED here. M and both conditional fields
are still defined by the same density's actual integrals. -/
theorem actual_conditional_moment_weak_from_budgets
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hpi : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0)) (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hV2p : Integrable (fun z => (V z)^2*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq0 : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x)) (hq : ScalarLocallyPositive q)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume) :
    HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x*
        (actualCenteredMean p D V S x+actualVarianceLogMean p V Vx x)) := by
  have hA := variance_moment_weak_derivative p D V Vx hp hV hVp hVD hVxp
  have hM2 := conditional_square_moment_integrable p V q hpi hp0 hVp hV2p hm hq0
  obtain ⟨hi,hQi,hMi,hAxi,hAQ⟩ := scalar_conditional_quotient_estimates
    (varianceMoment p V) (varianceMomentDerivative p D V Vx) q S hA.1 hA.2.1 hqs hq0 hq
    hM2.locallyIntegrable hS2.locallyIntegrable
  exact actual_conditional_moment_weak_derivative p D V Vx q S hpi hp0 hV0 hp hV hVp hVD hVxp
    hm hq0 hqs hi hQi hMi hAxi hAQ
end
end LSV
