import LSV.CalibratedWeakConnection
import LSV.CalibratedRootMomentBudgets

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- The scalar mixed source is controlled with the EXACT conjugate exponents;
no second moment of the variance is needed. -/
theorem weighted_variance_score_holder
    (p V : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (h k : ℝ)
    (hh : h.HolderConjugate k)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hVm : AEStronglyMeasurable V volume) (hSm : AEStronglyMeasurable S volume)
    (hVh : Integrable (fun z => p z*|V z|^h) volume)
    (hSk : Integrable (fun x => q x*|S x|^k) volume) :
    Integrable (fun z => V z*p z*S z.1) volume := by
  have hSkLift := integrable_conditional_lift p q (fun x => |S x|^k) hp hp0 hm
    (hSm.aemeasurable.norm.pow_const k).aestronglyMeasurable hSk
  apply ((hVh.div_const h).add (hSkLift.div_const k)).mono'
    ((hVm.mul hp.aestronglyMeasurable).mul hSm.comp_fst)
  filter_upwards [hp0] with z hz
  have hy := Real.young_inequality_of_nonneg (abs_nonneg (V z)) (abs_nonneg (S z.1)) hh
  change |V z*p z*S z.1| ≤ p z*|V z|^h/h+|S z.1|^k*p z/k
  rw [abs_mul,abs_mul,abs_of_nonneg hz]
  calc
    |V z| *p z*|S z.1| = p z*(|V z| *|S z.1|) := by ring
    _ ≤ p z*(|V z|^h/h+|S z.1|^k/k) := mul_le_mul_of_nonneg_left hy hz
    _ = p z*|V z|^h/h+|S z.1|^k*p z/k := by ring

/-- The mixed moment of the ACTUAL variance marginal is derived by Fubini. -/
theorem variance_marginal_score_from_holder
    (p V : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (h k : ℝ)
    (hh : h.HolderConjugate k)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hVm : AEStronglyMeasurable V volume) (hSm : AEStronglyMeasurable S volume)
    (hVh : Integrable (fun z => p z*|V z|^h) volume)
    (hSk : Integrable (fun x => q x*|S x|^k) volume) :
    Integrable (fun x => varianceMoment p V x*S x) volume := by
  have hi := weighted_variance_score_holder p V q S h k hh hp hp0 hm hVm hSm hVh hSk
  convert hi.integral_prod_left using 1
  ext x
  exact (integral_mul_const (S x) (fun y => V (x,y)*p (x,y))).symm

/-- Conditional differentiation WITHOUT V²p. Only one available conjugate
variance/score pair is used. The weighted derivative VD remains explicit:
it must be obtained from the construction whenever this representation is used. -/
theorem actual_conditional_moment_weak_from_holder
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (h k : ℝ)
    (hh : h.HolderConjugate k)
    (hpi : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0))
    (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq0 : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x))
    (hq : ScalarLocallyPositive q)
    (hVh : Integrable (fun z => p z*|V z|^h) volume)
    (hSk : Integrable (fun x => q x*|S x|^k) volume) :
    HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x*actualCenterShift p D V Vx S x) := by
  have hA := variance_moment_weak_derivative p D V Vx hp hV hVp hVD hVxp
  have hqm := hqs.1.aestronglyMeasurable
  have hSm : AEStronglyMeasurable S volume := by
    apply (ae_real_div hqs.2.1.aestronglyMeasurable hqm).congr
    filter_upwards [hq0] with x hx
    change (q x*S x)/q x=S x
    field_simp
  have hAS := variance_marginal_score_from_holder p V q S h k hh hpi hp0 hm
    hV.1.aestronglyMeasurable hSm hVh hSk
  have hi := scalar_div_locally_integrable (fun _ => 1) q (locallyIntegrable_const (1 : ℝ)) hqm hq
  have hQ1 := scalar_div_locally_integrable (fun x => q x*S x) q hqs.2.1 hqm hq
  have hQ2 := scalar_div_locally_integrable (fun x => (q x*S x)/q x) q hQ1 hqm hq
  have hQi : LocallyIntegrable (fun x => (q x*S x)/(q x)^2) volume := by
    simpa only [div_div,pow_two] using hQ2
  have hMi := scalar_div_locally_integrable (varianceMoment p V) q hA.1 hqm hq
  have hAxi := scalar_div_locally_integrable (varianceMomentDerivative p D V Vx) q hA.2.1 hqm hq
  have hAQ1 := scalar_div_locally_integrable (fun x => varianceMoment p V x*S x) q hAS.locallyIntegrable hqm hq
  have hAQ : LocallyIntegrable (fun x => varianceMoment p V x*(q x*S x)/(q x)^2) volume := by
    apply hAQ1.congr
    filter_upwards [hq0] with x hx
    change varianceMoment p V x*S x/q x=varianceMoment p V x*(q x*S x)/(q x)^2
    field_simp
    <;> ring
  exact actual_conditional_moment_weak_derivative p D V Vx q S hpi hp0 hV0 hp hV hVp hVD hVxp
    hm hq0 hqs (by simpa only [one_div] using hi) hQi hMi hAxi hAQ
set_option maxHeartbeats 1400000 in
/-- Actual weak flux derivative using a conjugate moment pair instead of V²p.
The weighted derivative inputs are displayed and are not silently promoted
to assumptions of the general existence theorem. -/
theorem actual_calibrated_flux_weak_from_holder
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (h k : ℝ)
    (hh : h.HolderConjugate k)
    (hpi : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0)) (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq0 : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x)) (hq : ScalarLocallyPositive q)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hVh : Integrable (fun z => p z*|V z|^h) volume)
    (hSk : Integrable (fun x => q x*|S x|^k) volume)
    (hG : Integrable (fun z => (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1) volume) :
    Integrable (actualFluxDerivative p D V Vx q S) volume ∧
      HasWeakDirectionalDerivative (actualCalibratedFlux p V q) (actualFluxDerivative p D V Vx q S) (1,0) ∧
      HasWeakScalarDerivative (actualConditionalMoment p V q)
        (fun x => actualConditionalMoment p V q x*actualCenterShift p D V Vx S x) := by
  have hM := actual_conditional_moment_weak_from_holder p D V Vx q S h k hh hpi hp0 hV0 hp hV
    hVp hVD hVxp hm hq0 hqs hq hVh hSk
  have hMl := actual_conditional_moment_weak_lift p D V Vx q S hM
  have hqi : Integrable q volume := hpi.integral_prod_left.congr hm
  obtain ⟨hSm,hqS⟩ := scalar_score_integrable_from_weak_square q S hqi hq0 hqs hS2
  have hCF := actual_conditional_shift_flux_integrable p D V Vx q S hpi hp0 hV0 hVp hVD hVxp hm hq0 hSm hqS hG
  obtain ⟨hFi,-,-⟩ := actual_calibrated_flux_integrable p V q hpi hp0 hV0 hVp hm hq0
  have hMpos := actual_conditional_moment_positive p V q hpi hp0 hV0 hVp hm hq0
  have hnz : ∀ᵐ z : ℝ × ℝ ∂volume, actualConditionalMoment p V q z.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (hMpos.mono (fun x hx => ne_of_gt hx))
  have hNweak := local_weak_product V Vx p D (1,0) hV hp
    hVp.locallyIntegrable hVD.locallyIntegrable hVxp.locallyIntegrable
  have hND : Integrable (fun z => (V z*p z)*(actualConditionalMoment p V q z.1*
      actualCenterShift p D V Vx S z.1)/(actualConditionalMoment p V q z.1)^2) volume := by
    apply hCF.congr
    filter_upwards [hnz] with z hz
    dsimp [actualCalibratedFlux]
    field_simp
    <;> ring
  have hquot := local_weak_quotient_weighted (fun z => V z*p z) (fun z => Vx z*p z+V z*D z)
    (fun z => actualConditionalMoment p V q z.1)
    (fun z => actualConditionalMoment p V q z.1*actualCenterShift p D V Vx S z.1)
    (1,0) hNweak hMl hnz hFi.locallyIntegrable hG.locallyIntegrable hND.locallyIntegrable
  have he (z : ℝ × ℝ) :
      (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1-
        (V z*p z)*(actualConditionalMoment p V q z.1*actualCenterShift p D V Vx S z.1)/(actualConditionalMoment p V q z.1)^2 =
      actualFluxDerivative p D V Vx q S z := by
    dsimp [actualFluxDerivative,actualCalibratedFlux]
    by_cases hz : actualConditionalMoment p V q z.1=0
    · simp [hz]
    · field_simp
      <;> ring
  have hDFi : Integrable (actualFluxDerivative p D V Vx q S) volume := hG.sub hCF
  refine ⟨hDFi,?_,hM⟩
  change HasWeakDirectionalDerivative (fun z => V z*p z/actualConditionalMoment p V q z.1)
    (actualFluxDerivative p D V Vx q S) (1,0)
  simpa only [he] using hquot

end
end LSV
