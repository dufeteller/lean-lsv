import LSV.WeakInverseQuotient
import LSV.WeakConditionalScoreCentering

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- A background constant need not be L1 on the infinite plane. It is
handled separately, rather than adding a vacuous L1 assumption on a
uniformly positive coefficient. -/
theorem weak_product_with_background
    (p D b B : (ℝ × ℝ) → ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hb : Integrable b volume) (hB : Integrable B volume)
    (hpb : Integrable (fun z => p z*b z) volume)
    (hpB : Integrable (fun z => p z*B z) volume)
    (hDb : Integrable (fun z => D z*b z) volume) (c : ℝ) (v : ℝ × ℝ)
    (hwp : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (hwb : ∀ φ : smoothCompactTests, (∫ z, B z*φ z) = -(∫ z, b z*smoothTestDerivative v φ z)) :
    Integrable (fun z => (c+b z)*p z) volume ∧
      Integrable (fun z => (c+b z)*D z+B z*p z) volume ∧
      HasWeakDirectionalDerivative (fun z => (c+b z)*p z)
        (fun z => (c+b z)*D z+B z*p z) v := by
  have hprod := weak_product_integrable p D b B hp hD hb hB hpb hpB hDb v hwp hwb
  have hNi : Integrable (fun z => (c+b z)*p z) volume := by
    convert (hp.const_mul c).add hpb using 1
    ext z; simp only [Pi.add_apply]; ring
  have hGi : Integrable (fun z => (c+b z)*D z+B z*p z) volume := by
    convert (hD.const_mul c).add (hDb.add hpB) using 1
    ext z; simp only [Pi.add_apply]; ring
  refine ⟨hNi,hGi,hNi.locallyIntegrable,hGi.locallyIntegrable,?_⟩
  intro φ
  have h1 := smooth_test_value_integrable volume D hD φ
  have h2 := smooth_test_value_integrable volume (fun z => D z*b z+p z*B z) (hDb.add hpB) φ
  have h3 := smooth_test_derivative_integrable volume p hp v φ
  have h4 := smooth_test_derivative_integrable volume (fun z => p z*b z) hpb v φ
  have heL : (∫ z, ((c+b z)*D z+B z*p z)*φ z) =
      c*(∫ z, D z*φ z)+(∫ z, (D z*b z+p z*B z)*φ z) := by
    rw [← integral_const_mul,← integral_add (h1.const_mul c) h2]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp only [Pi.add_apply]; ring)
  have heR : (∫ z, ((c+b z)*p z)*smoothTestDerivative v φ z) =
      c*(∫ z, p z*smoothTestDerivative v φ z)+(∫ z, (p z*b z)*smoothTestDerivative v φ z) := by
    rw [← integral_const_mul,← integral_add (h3.const_mul c) h4]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp only [Pi.add_apply]; ring)
  rw [heL,heR,hwp φ,hprod.2.2 φ]
  ring

/-- Genuine product-and-quotient differentiation of a flux Vp/M for weak
fields on a positive-background localization. The derivative of Vp/M is a
conclusion. This auxiliary theorem explicitly still needs the WEAK derivative
of the denominator; it does not manufacture the conditional-M identity.
The constant cM is allowed to depend on the localization/fixed torus. -/
theorem weak_flux_product_quotient
    (p D b B m H : (ℝ × ℝ) → ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hb : Integrable b volume) (hB : Integrable B volume)
    (hm : Integrable m volume) (hH : Integrable H volume)
    (hm0 : ∀ᵐ z ∂volume, 0 ≤ m z)
    (hpb : Integrable (fun z => p z*b z) volume)
    (hpB : Integrable (fun z => p z*B z) volume)
    (hDb : Integrable (fun z => D z*b z) volume)
    (cV cM : ℝ) (hcM : 0 < cM)
    (hNH : Integrable (fun z => ((cV+b z)*p z)*H z) volume) (v : ℝ × ℝ)
    (hwp : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (hwb : ∀ φ : smoothCompactTests, (∫ z, B z*φ z) = -(∫ z, b z*smoothTestDerivative v φ z))
    (hwm : ∀ φ : smoothCompactTests, (∫ z, H z*φ z) = -(∫ z, m z*smoothTestDerivative v φ z)) :
    HasWeakDirectionalDerivative (fun z => ((cV+b z)*p z)/(m z+cM))
      (fun z => ((cV+b z)*D z+B z*p z)/(m z+cM)-
        ((cV+b z)*p z)*H z/(m z+cM)^2) v := by
  obtain ⟨hN,hG,hNG⟩ := weak_product_with_background p D b B hp hD hb hB hpb hpB hDb cV v hwp hwb
  exact weak_quotient_positive_background (fun z => (cV+b z)*p z)
    (fun z => (cV+b z)*D z+B z*p z) m H hN hG hm hH hm0 hNH v hNG.2.2 hwm cM hcM
end
end LSV
