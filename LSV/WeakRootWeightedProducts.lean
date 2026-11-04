import LSV.ActualWeakClosure

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- Weighted Holder on the original density measure, proved using Young.
The exponents are not replaced by two. -/
theorem density_weighted_product_holder
    (p U W : (ℝ × ℝ) → ℝ) (r k : ℝ) (hh : r.HolderConjugate k)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hU : AEStronglyMeasurable U volume) (hW : AEStronglyMeasurable W volume)
    (hUr : Integrable (fun z => p z*|U z|^r) volume)
    (hWk : Integrable (fun z => p z*|W z|^k) volume) :
    Integrable (fun z => W z*(p z*U z)) volume := by
  apply ((hUr.div_const r).add (hWk.div_const k)).mono'
    (hW.mul (hp.aestronglyMeasurable.mul hU))
  filter_upwards [hp0] with z hz
  have hy := Real.young_inequality_of_nonneg (abs_nonneg (U z)) (abs_nonneg (W z)) hh
  change |W z*(p z*U z)| ≤ p z*|U z|^r/r+p z*|W z|^k/k
  rw [abs_mul,abs_mul,abs_of_nonneg hz]
  calc
    |W z| *(p z*|U z|) = p z*(|U z| *|W z|) := by ring
    _ ≤ p z*(|U z|^r/r+|W z|^k/k) := mul_le_mul_of_nonneg_left hy hz
    _ = p z*|U z|^r/r+p z*|W z|^k/k := by ring

/-- Reverse the root-gradient identity with its exact exponent, including
p=0 by the proved vanishing of a nonnegative weak derivative on its zero set. -/
theorem weak_score_power_from_root
    (p D : (ℝ × ℝ) → ℝ) (r : ℝ) (hr : 1 < r)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hw : HasWeakDirectionalDerivative p D (1,0))
    (hroot : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume) :
    Integrable (fun z => p z*|D z/p z|^r) volume := by
  have hz := weak_nonnegative_derivative_zero_set p D hp hD hp0 (1,0) hw.2.2
  have hc : (1/r)^r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) r)
  apply (hroot.div_const ((1/r)^r)).congr
  filter_upwards [hp0,hz] with z hpz hzero
  rw [rootGradient_power_identity r (p z) (D z/p z) (D z) hr hpz
    (weak_score_identity (p z) (D z) hzero)]
  field_simp

/-- The weighted derivative WD is DERIVED from the root gradient and a
coefficient moment. This is the fixed-approximation estimate used to justify
moment differentiation; its constants need not be uniform in that approximation. -/
theorem weak_derivative_weighted_from_root
    (p D W : (ℝ × ℝ) → ℝ) (r k : ℝ) (hh : r.HolderConjugate k)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hw : HasWeakDirectionalDerivative p D (1,0))
    (hW : AEStronglyMeasurable W volume)
    (hroot : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume)
    (hWk : Integrable (fun z => p z*|W z|^k) volume) :
    Integrable (fun z => W z*D z) volume := by
  have hr : 1 < r := hh.lt
  have hscore := weak_score_power_from_root p D r hr hp hD hp0 hw hroot
  have hzero := weak_nonnegative_derivative_zero_set p D hp hD hp0 (1,0) hw.2.2
  have hi := density_weighted_product_holder p (fun z => D z/p z) W r k hh hp hp0
    (ae_real_div hD.aestronglyMeasurable hp.aestronglyMeasurable) hW hscore hWk
  apply hi.congr
  filter_upwards [hzero] with z hz
  rw [← weak_score_identity (p z) (D z) hz]

/-- The other quotient budget is also derived: (Vxp+VD)/M is the sum of
wD and F*(Vx/V). No weak derivative or lower bound of M is assumed here.
Only actual density/root/coefficient moment estimates are used. -/
theorem normalized_numerator_from_root_and_log_source
    (p D V Vx : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ)
    (r k : ℝ) (hh : r.HolderConjugate k)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hw : HasWeakDirectionalDerivative p D (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hVm : AEStronglyMeasurable V volume) (hVxm : AEStronglyMeasurable Vx volume)
    (hroot : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume)
    (hwk : Integrable (fun z => p z*|V z/actualConditionalMoment p V q z.1|^k) volume)
    (hlog : Integrable (fun z => actualCalibratedFlux p V q z*(Vx z/V z)^2) volume) :
    Integrable (fun z => (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1) volume := by
  have hqi : Integrable q volume := hp.integral_prod_left.congr hm
  have hAi : Integrable (varianceMoment p V) volume := hVp.integral_prod_left
  have hMm := ae_real_div hAi.aestronglyMeasurable hqi.aestronglyMeasurable
  have hwm := ae_real_div hVm hMm.comp_fst
  have hWD := weak_derivative_weighted_from_root p D
    (fun z => V z/actualConditionalMoment p V q z.1) r k hh hp hD hp0 hw hwm hroot hwk
  obtain ⟨hFi,_,hF0⟩ := actual_calibrated_flux_integrable p V q hp hp0 hV hVp hm hq
  have hFL := integrable_weighted_score_of_square volume (actualCalibratedFlux p V q)
    (fun z => Vx z/V z) hFi hF0 (ae_real_div hVxm hVm) hlog
  apply (hWD.add hFL).congr
  filter_upwards [hV] with z hv
  dsimp [actualCalibratedFlux]
  field_simp [ne_of_gt hv]
  <;> ring

/-- Direct connection with the two former derivative-integrability inputs
DISCHARGED by root estimates. This is a fixed-approximation theorem: the
moments of order t of V and w are not claimed uniform in the singular or
positive-factor limit. The book supplies such fixed-n estimates before
using the variational route for uniform passage. There is no separate V²p premise or lower M bound; the order-t moments
are explicitly fixed-n and must not be imposed on the singular limit. -/
theorem actual_weak_connection_from_root_budgets
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (a : (ℝ × ℝ) → ℝ)
    (r t h k : ℝ) (hrt : r.HolderConjugate t) (hhk : h.HolderConjugate k)
    (hpi : Integrable p volume) (hDi : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0))
    (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hVxm : AEStronglyMeasurable Vx volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq0 : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x))
    (hq : ScalarLocallyPositive q)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hVh : Integrable (fun z => p z*|V z|^h) volume)
    (hSk : Integrable (fun x => q x*|S x|^k) volume)
    (hroot : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume)
    (hVt : Integrable (fun z => p z*|V z|^t) volume)
    (hwt : Integrable (fun z => p z*|V z/actualConditionalMoment p V q z.1|^t) volume)
    (hwh : Integrable (fun z => p z*(V z/actualConditionalMoment p V q z.1)^h) volume)
    (hLk : Integrable (fun z => p z*|Vx z/V z|^(2*k)) volume) :
    HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x*actualCenterShift p D V Vx S x) ∧
    HasWeakDirectionalDerivative (actualCalibratedFlux p V q)
      (actualFluxDerivative p D V Vx q S) (1,0) ∧
    (∀ᵐ x ∂volume,
      (∫ y, actualCalibratedFlux p V q (x,y)*(D (x,y)/p (x,y)-S x))/q x =
        actualCenteredMean p D V S x ∧
      (∫ y, actualCalibratedFlux p V q (x,y)*(Vx (x,y)/V (x,y)))/q x =
        actualVarianceLogMean p V Vx x) ∧
    (∀ᵐ z ∂volume,
      actualFluxDerivative p D V Vx q S z-
        (S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z =
        actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1) ∧
      a z*(actualFluxDerivative p D V Vx q S z-
        (S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z)^2/
          actualCalibratedFlux p V q z =
        a z*actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1)^2) := by
  obtain ⟨hFi,_,_⟩ := actual_calibrated_flux_integrable p V q hpi hp0 hV0 hVp hm hq0
  have hMpos := actual_conditional_moment_positive p V q hpi hp0 hV0 hVp hm hq0
  have hMl : ∀ᵐ z : ℝ × ℝ ∂volume, 0 < actualConditionalMoment p V q z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hMpos
  have hw0 : ∀ᵐ z ∂volume, 0 ≤ V z/actualConditionalMoment p V q z.1 := by
    filter_upwards [hV0,hMl] with z hv hmz
    exact div_nonneg hv.le hmz.le
  have hcal : actualCalibratedFlux p V q =ᵐ[volume]
      (fun z => p z*(V z/actualConditionalMoment p V q z.1)) :=
    ae_of_all _ (fun z => by dsimp [actualCalibratedFlux]; ring)
  have hlog := calibrated_log_source_from_holder p
    (fun z => V z/actualConditionalMoment p V q z.1) (actualCalibratedFlux p V q)
    (fun z => Vx z/V z) h k hhk hp0 hw0 hcal hFi.aestronglyMeasurable
    (ae_real_div hVxm hV.1.aestronglyMeasurable) hwh hLk
  have hVD := weak_derivative_weighted_from_root p D V r t hrt hpi hDi hp0 hp
    hV.1.aestronglyMeasurable hroot hVt
  have hG := normalized_numerator_from_root_and_log_source p D V Vx q r t hrt
    hpi hDi hp0 hV0 hp hVp hm hq0 hV.1.aestronglyMeasurable hVxm hroot hwt hlog
  obtain ⟨_,_,_,hDF,hM,hfields,henergy⟩ := actual_weak_calibrated_closure p D V Vx q S a h k hhk
    hpi hDi hp0 hV0 hp hV hVp hVD hVxp hm hq0 hqs hq hS2 hVh hSk hG
  exact ⟨hM,hDF,hfields,henergy⟩
end
end LSV
