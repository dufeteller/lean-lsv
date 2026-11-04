import LSV.ActualRootConditionalField

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- The full direct weak connection at a fixed approximation. Every conditional
field is defined from p. Product, marginal and quotient identities are proved,
not input. The conjugate pair can be arbitrarily close to the available moment
endpoint; no second variance moment or positive lower bound on M is required.
The displayed weighted derivative budgets remain explicit: this theorem must
not be read as deriving those budgets from the original coefficient assumptions. -/
theorem actual_weak_calibrated_closure
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (a : (ℝ × ℝ) → ℝ)
    (h k : ℝ) (hh : h.HolderConjugate k)
    (hpi : Integrable p volume) (hDi : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0))
    (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq0 : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x))
    (hq : ScalarLocallyPositive q)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hVh : Integrable (fun z => p z*|V z|^h) volume)
    (hSk : Integrable (fun x => q x*|S x|^k) volume)
    (hG : Integrable (fun z => (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1) volume) :
    Integrable (actualCalibratedFlux p V q) volume ∧
    ((fun x => ∫ y, actualCalibratedFlux p V q (x,y)) =ᵐ[volume] q) ∧
    Integrable (actualFluxDerivative p D V Vx q S) volume ∧
    HasWeakDirectionalDerivative (actualCalibratedFlux p V q)
      (actualFluxDerivative p D V Vx q S) (1,0) ∧
    HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x*actualCenterShift p D V Vx S x) ∧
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
  obtain ⟨hFi,hFm,_⟩ := actual_calibrated_flux_integrable p V q hpi hp0 hV0 hVp hm hq0
  obtain ⟨hDFi,hDF,hM⟩ := actual_calibrated_flux_weak_from_holder p D V Vx q S h k hh
    hpi hp0 hV0 hp hV hVp hVD hVxp hm hq0 hqs hq hS2 hVh hSk hG
  exact ⟨hFi,hFm,hDFi,hDF,hM,
    actual_conditional_score_fields_ae p D V Vx q S hpi hDi hp0 hV0 hVp hVD hVxp hp hm hq0,
    actual_centered_flux_score_energy_ae p D V Vx q S a hpi hDi hp0 hV0 hVp hp hm hq0⟩

/-- The normalized numerator derivative is genuinely the flux-weighted raw
score, including the zero set of p. This is used to obtain its integrability
from an available raw-score budget, rather than adding a separate quotient
integrability assumption. -/
theorem actual_normalized_numerator_score_ae
    (p D V Vx : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ)
    (hpi : Integrable p volume) (hDi : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hp : HasWeakDirectionalDerivative p D (1,0))
    (hV : ∀ᵐ z ∂volume, 0 < V z) :
    (fun z => (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1) =ᵐ[volume]
      (fun z => actualCalibratedFlux p V q z*(D z/p z+Vx z/V z)) := by
  have hz := weak_nonnegative_derivative_zero_set p D hpi hDi hp0 (1,0) hp.2.2
  filter_upwards [hz,hV] with z hzero hv
  by_cases hpz : p z=0
  · simp [hpz,hzero hpz,actualCalibratedFlux]
  · dsimp [actualCalibratedFlux]
    field_simp [hpz,ne_of_gt hv]
    <;> ring

/-- A raw-score square budget discharges normalized numerator integrability.
This is an alternative analytic estimate, NOT a replacement hypothesis of the
unified existence theorem: the latter uses centered variational energy first. -/
theorem actual_normalized_numerator_integrable_from_score_square
    (p D V Vx : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ)
    (hpi : Integrable p volume) (hDi : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hVxm : AEStronglyMeasurable Vx volume)
    (hVm : AEStronglyMeasurable V volume)
    (hscore : Integrable (fun z => actualCalibratedFlux p V q z*(D z/p z+Vx z/V z)^2) volume) :
    Integrable (fun z => (Vx z*p z+V z*D z)/actualConditionalMoment p V q z.1) volume := by
  obtain ⟨hFi,_,hF0⟩ := actual_calibrated_flux_integrable p V q hpi hp0 hV hVp hm hq
  have hraw := (ae_real_div hDi.aestronglyMeasurable hpi.aestronglyMeasurable).add
    (ae_real_div hVxm hVm)
  have hi := integrable_weighted_score_of_square volume (actualCalibratedFlux p V q)
    (fun z => D z/p z+Vx z/V z) hFi hF0 hraw hscore
  exact hi.congr (actual_normalized_numerator_score_ae p D V Vx q hpi hDi hp0 hp hV).symm

/-- Uniqueness of a weak directional derivative is a consequence of testing
against all compact smooth functions. No representative equality is assumed. -/
theorem weak_directional_derivative_unique
    (f D E : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hD : HasWeakDirectionalDerivative f D v)
    (hE : HasWeakDirectionalDerivative f E v) : D =ᵐ[volume] E := by
  have hz : ∀ᵐ z ∂volume, D z-E z=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hD.2.1.sub hE.2.1)
    intro g hg hk
    let φ : smoothCompactTests := ⟨g,hg,hk⟩
    have hd := hD.2.2 φ
    have he := hE.2.2 φ
    have hiD := local_test_integrable D hD.2.1 φ
    have hiE := local_test_integrable E hE.2.1 φ
    have hi : (∫ z, (D z-E z)*g z)=0 := by
      simp_rw [sub_mul]
      rw [integral_sub hiD hiE]
      linarith
    simpa only [smul_eq_mul,mul_comm,Pi.sub_apply] using hi
  exact hz.mono (fun z hx => sub_eq_zero.mp hx)

/-- Once the direct connection is available, the derivative obtained by the
variational dissipation construction is forced to be the SAME conditional
quotient derivative. In particular no independent flux derivative may be
substituted in the energy identity. Applies to any variational construction
returning the displayed weak derivative; it makes no extra energy premise. -/
theorem actual_variational_flux_derivative_identification
    (p D V Vx H : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hDirect : HasWeakDirectionalDerivative (actualCalibratedFlux p V q)
      (actualFluxDerivative p D V Vx q S) (1,0))
    (hVariational : HasWeakDirectionalDerivative (actualCalibratedFlux p V q) H (1,0)) :
    H =ᵐ[volume] actualFluxDerivative p D V Vx q S :=
  weak_directional_derivative_unique _ _ _ _ hVariational hDirect

/-- Centering for the variational representative, with both m and n computed
from the original p. Zeros of p are included through the weak zero-set lemma.
The only link premise hDirect is itself a conclusion of
actual_weak_calibrated_closure, whose explicit budgets must be discharged at
the appropriate stage of the book's construction. -/
theorem actual_variational_centered_score_ae
    (p D V Vx H : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (a : (ℝ × ℝ) → ℝ)
    (hpi : Integrable p volume) (hDi : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hp : HasWeakDirectionalDerivative p D (1,0))
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hDirect : HasWeakDirectionalDerivative (actualCalibratedFlux p V q)
      (actualFluxDerivative p D V Vx q S) (1,0))
    (hVariational : HasWeakDirectionalDerivative (actualCalibratedFlux p V q) H (1,0)) :
    ∀ᵐ z ∂volume,
      H z-(S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z =
        actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1) ∧
      a z*(H z-(S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z)^2/
        actualCalibratedFlux p V q z =
        a z*actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1)^2 := by
  have he := actual_variational_flux_derivative_identification p D V Vx H q S hDirect hVariational
  have hc := actual_centered_flux_score_energy_ae p D V Vx q S a hpi hDi hp0 hV hVp hp hm hq
  filter_upwards [he,hc] with z hz hcz
  simpa only [hz] using hcz
end
end LSV
