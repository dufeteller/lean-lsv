import LSV.PlanarAdjointTaylorL1
import LSV.PlanarPartialDerivativeContinuity

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LSV
noncomputable section

/-- The source-coordinate adjoint remainder is exactly the translation
remainder, with displacement minus r times z. -/
theorem planarAdjointSourceRemainder_eq_translation
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (r : ℝ) (x z : ℝ × ℝ) :
    planarAdjointSourceRemainder F r x z =
      planarTaylorTranslationRemainder (fun y => F y z) (-r • z) x := by
  simp only [planarTaylorTranslationRemainder, planarAdjointSourceRemainder,
    planarSecondDifferential, map_smul, smul_apply, smul_eq_mul, neg_smul,
    map_neg, neg_apply, ← sub_eq_add_neg]
  ring

/-- The existing strong translation estimate, applied at a fixed innovation. -/
theorem planarAdjointSourceRemainder_spatial_L1
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (r : ℝ) (z : ℝ × ℝ)
    (hF : ContDiff ℝ 3 (fun x => F x z))
    (hD : Integrable (iteratedFDeriv ℝ 3 (fun x => F x z)) volume) :
    Integrable (fun x => planarAdjointSourceRemainder F r x z) volume ∧
    (∫x, |planarAdjointSourceRemainder F r x z|) ≤
      |r|^3 / 2 * (‖z‖^3 *
        ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖) := by
  have ht := planarTaylorTranslationRemainder_L1 (fun x => F x z) hF hD (-r • z)
  have he : planarTaylorTranslationRemainder (fun x => F x z) (-r • z) =
      (fun x => planarAdjointSourceRemainder F r x z) :=
    funext (fun x => (planarAdjointSourceRemainder_eq_translation F r x z).symm)
  rw [he] at ht
  refine ⟨ht.1, ht.2.trans_eq ?_⟩
  simp only [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow]
  ring

/-- Joint C3 regularity supplies actual joint measurability of the source
remainder, including its partial derivatives in the source coordinate. -/
theorem continuous_planarAdjointSourceRemainder
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ContDiff ℝ 3 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2))
    (r : ℝ) :
    Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      planarAdjointSourceRemainder F r w.1 w.2) := by
  have hD1 := continuous_partial_iteratedFDeriv
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2) 3 1 hF (by norm_num)
  have hD2 := continuous_partial_iteratedFDeriv
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2) 3 2 hF (by norm_num)
  have h1 : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      iteratedFDeriv ℝ 1 (fun x => F x w.2) w.1 (fun _ => w.2)) := by
    fun_prop
  have h2 : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      iteratedFDeriv ℝ 2 (fun x => F x w.2) w.1 (fun _ => w.2)) := by
    fun_prop
  simp only [iteratedFDeriv_one_apply] at h1
  simp only [iteratedFDeriv_two_apply] at h2
  have hshift : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      F (w.1-r • w.2) w.2) := by
    have hm : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        (w.1-r • w.2,w.2)) := by fun_prop
    exact hF.continuous.comp hm
  unfold planarAdjointSourceRemainder planarSecondDifferential
  exact ((hshift.sub hF.continuous).add (continuous_const.mul h1)).sub
    (continuous_const.mul h2)

/-- The strong Taylor remainder is integrable on source and innovation
space. The hypothesis is the genuine cubic-weighted third-derivative
budget, not the integrability of a postulated remainder. Fubini then
justifies the innovation integral for almost every source point. -/
theorem planarAdjointSourceRemainder_integrated_L1
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ContDiff ℝ 3 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2))
    (hD : ∀z : ℝ × ℝ,
      Integrable (iteratedFDeriv ℝ 3 (fun x => F x z)) volume)
    (hbudget : Integrable (fun z : ℝ × ℝ => ‖z‖^3 *
      ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖) volume)
    (r : ℝ) :
    Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      planarAdjointSourceRemainder F r w.1 w.2) (volume.prod volume) ∧
    (∀ᵐx ∂volume, Integrable (fun z => planarAdjointSourceRemainder F r x z) volume) ∧
    Integrable (fun x => ∫z, planarAdjointSourceRemainder F r x z) volume ∧
    (∫x, ∫z, |planarAdjointSourceRemainder F r x z|) ≤
      |r|^3 / 2 * (∫z, ‖z‖^3 *
        ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖) ∧
    (∫x, |∫z, planarAdjointSourceRemainder F r x z|) ≤
      |r|^3 / 2 * (∫z, ‖z‖^3 *
        ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖) := by
  let R : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun w => planarAdjointSourceRemainder F r w.1 w.2
  let W : (ℝ × ℝ) → ℝ := fun z => ‖z‖^3 *
    ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖
  have hRc : Continuous R := continuous_planarAdjointSourceRemainder F hF r
  have hslice (z : ℝ × ℝ) :
      Integrable (fun x => R (x,z)) volume ∧
      (∫x, ‖R (x,z)‖) ≤ |r|^3/2 * W z := by
    have hc : ContDiff ℝ 3 (fun x => F x z) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    simpa only [R, W, Real.norm_eq_abs] using
      planarAdjointSourceRemainder_spatial_L1 F r z hc (hD z)
  have hnormsm : StronglyMeasurable (fun z : ℝ × ℝ => ∫x, ‖R (x,z)‖) :=
    hRc.norm.stronglyMeasurable.integral_prod_left'
  have hnormi : Integrable (fun z : ℝ × ℝ => ∫x, ‖R (x,z)‖) volume :=
    (hbudget.const_mul (|r|^3/2)).mono' hnormsm.aestronglyMeasurable
      (ae_of_all _ (fun z => by
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact (hslice z).2))
  have hRi : Integrable R (volume.prod volume) :=
    (integrable_prod_iff' hRc.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun z => (hslice z).1), hnormi⟩
  have hbound : (∫x, ∫z, ‖R (x,z)‖) ≤ |r|^3/2 * ∫z, W z := by
    rw [integral_integral_swap hRi.norm]
    have hi := integral_mono hnormi (hbudget.const_mul (|r|^3/2))
      (fun z => (hslice z).2)
    simpa only [integral_const_mul] using hi
  refine ⟨hRi, hRi.prod_right_ae, hRi.integral_prod_left, ?_, ?_⟩
  · simpa only [R, W, Real.norm_eq_abs] using hbound
  · have hi := integral_mono hRi.integral_prod_left.norm hRi.integral_norm_prod_left
      (fun x => norm_integral_le_integral_norm (fun z => R (x,z)))
    simpa only [R, W, Real.norm_eq_abs] using hi.trans hbound

/-- A prescribed upper bound for the weighted derivative integral gives
the practical strong L1 error estimate after integrating the innovation. -/
theorem planarAdjointSourceRemainder_integrated_L1_le
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ContDiff ℝ 3 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2))
    (hD : ∀z : ℝ × ℝ,
      Integrable (iteratedFDeriv ℝ 3 (fun x => F x z)) volume)
    (hbudget : Integrable (fun z : ℝ × ℝ => ‖z‖^3 *
      ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖) volume)
    (Q : ℝ) (hQ : (∫z, ‖z‖^3 *
      ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖) ≤ Q) (r : ℝ) :
    (∫x, |∫z, planarAdjointSourceRemainder F r x z|) ≤ |r|^3*Q/2 := by
  have hi := planarAdjointSourceRemainder_integrated_L1 F hF hD hbudget r
  exact hi.2.2.2.2.trans (by
    calc
      _ ≤ |r|^3/2 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring)

end
end LSV
