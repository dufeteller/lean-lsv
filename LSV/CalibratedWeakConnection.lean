import LSV.ScalarQuotientEstimates
import LSV.ActualCalibratedFlux

open MeasureTheory Filter Set
namespace LSV
noncomputable section

def actualCenterShift (p D V Vx : (ℝ × ℝ) → ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  actualCenteredMean p D V S x+actualVarianceLogMean p V Vx x

def actualFluxDerivative (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1-
    actualCenterShift p D V Vx S z.1*actualCalibratedFlux p V q z

/-- Integrability of qS is derived from the scalar score square. -/
theorem scalar_score_integrable_from_weak_square
    (q S : ℝ → ℝ) (hqi : Integrable q volume) (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hw : HasWeakScalarDerivative q (fun x => q x*S x))
    (hS2 : Integrable (fun x => q x*(S x)^2) volume) :
    AEStronglyMeasurable S volume ∧ Integrable (fun x => q x*S x) volume := by
  have hSm : AEStronglyMeasurable S volume := by
    apply (ae_real_div hw.2.1.aestronglyMeasurable hw.1.aestronglyMeasurable).congr
    filter_upwards [hq] with x hx
    change (q x*S x)/q x=S x
    field_simp
  exact ⟨hSm,integrable_weighted_score_of_square volume q S hqi (hq.mono (fun x hx => hx.le)) hSm hS2⟩

set_option maxHeartbeats 1200000 in
/-- The extra quotient derivative term is DERIVED by marginal lifting.
Only the weighted derivative of the numerator and qS are used: no
unweighted inverse-M Sobolev estimate is added. -/
theorem actual_conditional_shift_flux_integrable
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hSm : AEStronglyMeasurable S volume) (hqS : Integrable (fun x => q x*S x) volume)
    (hG : Integrable (fun z => (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1) volume) :
    Integrable (fun z => actualCenterShift p D V Vx S z.1*actualCalibratedFlux p V q z) volume := by
  have hqi : Integrable q volume := hp.integral_prod_left.congr hm
  have hAi : Integrable (varianceMoment p V) volume := hVp.integral_prod_left
  have hCm : AEStronglyMeasurable (actualCenterShift p D V Vx S) volume :=
    ((ae_real_div hVD.integral_prod_left.aestronglyMeasurable hAi.aestronglyMeasurable).sub hSm).add
      (ae_real_div hVxp.integral_prod_left.aestronglyMeasurable hAi.aestronglyMeasurable)
  have hMpos := actual_conditional_moment_positive p V q hp hp0 hV0 hVp hm hq
  have he : (fun x => q x*actualCenterShift p D V Vx S x) =ᵐ[volume]
      (fun x => (∫ y, (Vx (x,y)*p (x,y)+V (x,y)*D (x,y))/actualConditionalMoment p V q x)-q x*S x) := by
    filter_upwards [hq,hMpos,hVD.prod_right_ae,hVxp.prod_right_ae] with x hx hMx hVDx hVxx
    have hqn : q x ≠ 0 := ne_of_gt hx
    have hAn : varianceMoment p V x ≠ 0 := by
      intro h0
      simp only [actualConditionalMoment,h0,zero_div] at hMx
      linarith
    rw [integral_div,integral_add hVxx hVDx]
    dsimp [actualCenterShift,actualCenteredMean,actualVarianceLogMean,actualConditionalMoment]
    field_simp [hqn,hAn]
    <;> ring
  have hqC : Integrable (fun x => q x*actualCenterShift p D V Vx S x) volume :=
    (hG.integral_prod_left.sub hqS).congr he.symm
  obtain ⟨hFi,hFmass,hF0⟩ := actual_calibrated_flux_integrable p V q hp hp0 hV0 hVp hm hq
  exact integrable_conditional_lift (actualCalibratedFlux p V q) q (actualCenterShift p D V Vx S)
    hFi hF0 hFmass hCm hqC

set_option maxHeartbeats 1400000 in
/-- Weak p, the ACTUAL conditional moment, and the ACTUAL calibrated flux
are connected by derived product, marginal and quotient rules. M_x and
F_x are both conclusions. All fields refer to the same primitive density.
The weighted numerator-derivative estimate hG is explicit; its derivation
from the approximation's gradient/weight estimates remains part of the
full existence assembly, rather than a new coefficient hypothesis. -/
theorem actual_calibrated_flux_weak_from_budgets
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
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hG : Integrable (fun z => (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1) volume) :
    Integrable (actualFluxDerivative p D V Vx q S) volume ∧
      HasWeakDirectionalDerivative (actualCalibratedFlux p V q) (actualFluxDerivative p D V Vx q S) (1,0) ∧
      HasWeakScalarDerivative (actualConditionalMoment p V q)
        (fun x => actualConditionalMoment p V q x*actualCenterShift p D V Vx S x) := by
  have hM := actual_conditional_moment_weak_from_budgets p D V Vx q S hpi hp0 hV0 hp hV
    hVp hVD hVxp hV2p hm hq0 hqs hq hS2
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

/-- Centered derivative identity with the same raw conditional fields. No
p in a denominator is used here, so zeros of the joint density are harmless. -/
theorem actual_calibrated_centered_derivative
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (z : ℝ × ℝ)
    (hV : V z ≠ 0) (hM : actualConditionalMoment p V q z.1 ≠ 0) :
    actualFluxDerivative p D V Vx q S z-
      (S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z =
    (V z/actualConditionalMoment p V q z.1)*
      (D z-(S z.1+actualCenteredMean p D V S z.1)*p z) := by
  dsimp [actualFluxDerivative,actualCenterShift,actualCalibratedFlux]
  field_simp [hV,hM]
  <;> ring

/-- Equality of the two centered quotient energies, including p=0. This is
an a.e. algebraic identity to be combined with the already verified weak
root chain and variational energy identification. -/
theorem actual_calibrated_centered_energy
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (a : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ)
    (hV : V z ≠ 0) (hM : actualConditionalMoment p V q z.1 ≠ 0) :
    a z*(actualFluxDerivative p D V Vx q S z-
      (S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z)^2/
      actualCalibratedFlux p V q z =
    a z*(V z/actualConditionalMoment p V q z.1)*
      (D z-(S z.1+actualCenteredMean p D V S z.1)*p z)^2/p z := by
  rw [actual_calibrated_centered_derivative p D V Vx q S z hV hM]
  by_cases hpz : p z=0
  · simp [actualCalibratedFlux,hpz]
  · dsimp [actualCalibratedFlux]
    field_simp [hV,hM,hpz]
    <;> ring
end
end LSV
