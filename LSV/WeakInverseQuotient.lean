import LSV.WeakProductRule

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Subtracting the constant background is essential on the infinite plane:
the inverse of a positive integrable function need not itself be integrable. -/
def shiftedInverse (c s : ℝ) : ℝ := -s/(c*(s+c))
def shiftedInverseDeriv (c s : ℝ) : ℝ := -1/(s+c)^2

theorem shiftedInverse_hasDerivAt (c : ℝ) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (shiftedInverse c) (shiftedInverseDeriv c s) s := by
  have hn : c*(s+c) ≠ 0 := by positivity
  convert (hasDerivAt_id s).neg.div
    (((hasDerivAt_id s).add_const c).const_mul c) hn using 1
  · ext x; rfl
  · dsimp [shiftedInverseDeriv]
    field_simp
    <;> ring

theorem shiftedInverse_bounds (c : ℝ) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    |-1/(c*(s+c))| ≤ 1/c^2 ∧ |shiftedInverseDeriv c s| ≤ 1/c^2 := by
  have hd : 0 < s+c := by linarith
  have hd1 : c^2 ≤ c*(s+c) := by nlinarith
  have hd2 : c^2 ≤ (s+c)^2 := by nlinarith
  constructor
  · have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (sq_pos_of_pos hc) hd1
    simpa [abs_div,abs_of_pos (mul_pos hc hd)] using hh
  · have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (sq_pos_of_pos hc) hd2
    simpa [shiftedInverseDeriv,abs_div,abs_of_pos (sq_pos_of_pos hd)] using hh

/-- Actual weak identity for a C1 spatial function, used only on constructed
smooth approximants below. -/
theorem differentiable_weak_identity (f : (ℝ × ℝ) → ℝ) (hf : Differentiable ℝ f)
    (v : ℝ × ℝ) (hdc : Continuous (fun z => fderiv ℝ f z v)) (φ : smoothCompactTests) :
    (∫ z, fderiv ℝ f z v*φ z) = -(∫ z, f z*smoothTestDerivative v φ z) := by
  have hdcφ : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const).continuous
  have hi1 : Integrable (fun z => fderiv ℝ f z v*φ z) volume :=
    (hdc.mul φ.property.1.continuous).integrable_of_hasCompactSupport φ.property.2.mul_left
  have hi2 : Integrable (fun z => f z*fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v) volume :=
    (hf.continuous.mul hdcφ).integrable_of_hasCompactSupport (φ.property.2.fderiv_apply ℝ v).mul_left
  have hi3 : Integrable (fun z => f z*φ z) volume :=
    (hf.continuous.mul φ.property.1.continuous).integrable_of_hasCompactSupport φ.property.2.mul_left
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun z _ => hf z) (fun z _ => φ.property.1.differentiable (by simp) z)
  change (∫ z, f z*smoothTestDerivative v φ z) = -(∫ z, fderiv ℝ f z v*φ z) at hh
  linarith

set_option maxHeartbeats 1400000 in
/-- Inverse chain for a weak nonnegative field plus a positive background.
The field need not be smooth or bounded. The positive constant is a LOCAL
or fixed-torus denominator bound; this theorem does not assert such a bound
for the whole-space conditional moment M. -/
theorem weak_shifted_inverse
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hw : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (c : ℝ) (hc : 0 < c) :
    Integrable (fun z => shiftedInverse c (p z)) volume ∧
      Integrable (fun z => shiftedInverseDeriv c (p z)*D z) volume ∧
      HasWeakDirectionalDerivative (fun z => shiftedInverse c (p z))
        (fun z => shiftedInverseDeriv c (p z)*D z) v := by
  let pn := fun n => lsvMollify n p
  let Dn := fun n => lsvMollify n D
  let A := fun s : ℝ => -1/(c*(s+c))
  let B := shiftedInverseDeriv c
  have hpni (n : ℕ) : Integrable (pn n) volume := lsvMollify_integrable n p hp
  have hDni (n : ℕ) : Integrable (Dn n) volume := lsvMollify_integrable n D hD
  have hpn0 (n : ℕ) (z : ℝ × ℝ) : 0 ≤ pn n z := lsvMollify_nonneg n p hp0 z
  have hA (f : (ℝ × ℝ) → ℝ) (hfm : AEStronglyMeasurable f volume) :
      AEStronglyMeasurable (fun z => A (f z)) volume := by
    exact ae_real_div aestronglyMeasurable_const
      ((hfm.add_const c).const_mul c)
  have hB (f : (ℝ × ℝ) → ℝ) (hfm : AEStronglyMeasurable f volume) :
      AEStronglyMeasurable (fun z => B (f z)) volume :=
    ae_real_div aestronglyMeasurable_const ((hfm.add_const c).pow 2)
  have ht := lsvMollify_ae_tendsto p hp
  have hAt : ∀ᵐ z ∂volume, Tendsto (fun n => A (pn n z)) atTop (𝓝 (A (p z))) := by
    filter_upwards [ht,hp0] with z hz hz0
    exact tendsto_const_nhds.div ((hz.add_const c).const_mul c) (by dsimp; positivity)
  have hBt : ∀ᵐ z ∂volume, Tendsto (fun n => B (pn n z)) atTop (𝓝 (B (p z))) := by
    filter_upwards [ht,hp0] with z hz hz0
    exact tendsto_const_nhds.div ((hz.add_const c).pow 2) (by dsimp; positivity)
  have hval := bounded_multiplier_L1 pn (fun n z => A (pn n z)) p (fun z => A (p z)) (1/c^2)
    hpni hp (fun n => hA _ (hpni n).aestronglyMeasurable) (hA _ hp.aestronglyMeasurable)
    (by positivity) (fun n => ae_of_all _ (fun z => (shiftedInverse_bounds c hc _ (hpn0 n z)).1)) hAt (lsvMollify_L1 p hp)
  have hgrad := bounded_multiplier_L1 Dn (fun n z => B (pn n z)) D (fun z => B (p z)) (1/c^2)
    hDni hD (fun n => hB _ (hpni n).aestronglyMeasurable) (hB _ hp.aestronglyMeasurable)
    (by positivity) (fun n => ae_of_all _ (fun z => (shiftedInverse_bounds c hc _ (hpn0 n z)).2)) hBt (lsvMollify_L1 D hD)
  have hid (s : ℝ) : A s*s = shiftedInverse c s := by dsimp [A,shiftedInverse]; ring
  simp_rw [hid] at hval
  refine ⟨hval.1,hgrad.1,⟨hval.1.locallyIntegrable,hgrad.1.locallyIntegrable,?_⟩⟩
  intro φ
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hdc : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const).continuous
  obtain ⟨E,hE⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hdc
  have hvali (n : ℕ) : Integrable (fun z => shiftedInverse c (pn n z)) volume := by
    have hh := (hpni n).bdd_mul (hA _ (hpni n).aestronglyMeasurable)
      (ae_of_all _ (fun z => (shiftedInverse_bounds c hc _ (hpn0 n z)).1))
    simpa only [Real.norm_eq_abs,hid] using hh
  have hgradi (n : ℕ) : Integrable (fun z => B (pn n z)*Dn n z) volume :=
    (hDni n).bdd_mul (hB _ (hpni n).aestronglyMeasurable)
      (ae_of_all _ (fun z => (shiftedInverse_bounds c hc _ (hpn0 n z)).2))
  have h1 := l1_test_integral_tendsto _ _ φ |C| hgradi hgrad.1
    φ.property.1.continuous.aestronglyMeasurable (abs_nonneg _) (ae_of_all _ (fun z => (hC z).trans (le_abs_self _))) hgrad.2
  have h2 := (l1_test_integral_tendsto _ _ (smoothTestDerivative v φ) |E| hvali hval.1
    hdc.aestronglyMeasurable (abs_nonneg _) (ae_of_all _ (fun z => (hE z).trans (le_abs_self _))) hval.2).neg
  have hn (n : ℕ) : (∫ z, (B (pn n z)*Dn n z)*φ z) =
      -(∫ z, shiftedInverse c (pn n z)*smoothTestDerivative v φ z) := by
    have hs := lsvMollify_smooth n p hp
    have hfd (z : ℝ × ℝ) := (shiftedInverse_hasDerivAt c hc (pn n z) (hpn0 n z)).comp_hasFDerivAt z
      (hs.differentiable (by simp) z).hasFDerivAt
    have hd (z : ℝ × ℝ) : fderiv ℝ (fun z => shiftedInverse c (pn n z)) z v = B (pn n z)*Dn n z := by
      have hh := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T v) (hfd z).fderiv
      have hd0 := weak_derivative_mollify p D hp v hw n z
      simpa only [ContinuousLinearMap.smul_apply,smul_eq_mul,Function.comp_def,hd0] using hh
    have hcont : Continuous (fun z => B (pn n z)*Dn n z) := by
      dsimp [B,shiftedInverseDeriv]
      exact (continuous_const.div ((hs.continuous.add_const c).pow 2)
        (fun z => ne_of_gt (sq_pos_of_pos (by linarith [hpn0 n z])))).mul (lsvMollify_smooth n D hD).continuous
    have hh := differentiable_weak_identity (fun z => shiftedInverse c (pn n z))
      (fun z => (hfd z).differentiableAt) v (by simpa only [hd] using hcont) φ
    simpa only [hd] using hh
  rw [show (fun n => ∫ z, (B (pn n z)*Dn n z)*φ z) =
    (fun n => -(∫ z, shiftedInverse c (pn n z)*smoothTestDerivative v φ z)) from funext hn] at h1
  exact tendsto_nhds_unique h1 h2

set_option maxHeartbeats 1200000 in
/-- Quotient rule with a nonsmooth positive denominator c+p, proved from
weak product and inverse rules. The mixed integrability uD is explicit.
No boundedness or smoothness of the numerator or denominator is required.
The constant lower bound is an auxiliary local/fixed-torus bound, not a new
whole-space coefficient hypothesis. -/
theorem weak_quotient_positive_background
    (u U p D : (ℝ × ℝ) → ℝ)
    (hu : Integrable u volume) (hU : Integrable U volume)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (huD : Integrable (fun z => u z*D z) volume) (v : ℝ × ℝ)
    (hwu : ∀ φ : smoothCompactTests, (∫ z, U z*φ z) = -(∫ z, u z*smoothTestDerivative v φ z))
    (hwp : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (c : ℝ) (hc : 0 < c) :
    HasWeakDirectionalDerivative (fun z => u z/(p z+c))
      (fun z => U z/(p z+c)-u z*D z/(p z+c)^2) v := by
  obtain ⟨hbi,hBi,hbweak⟩ := weak_shifted_inverse p D hp hD hp0 v hwp c hc
  let b := fun z => shiftedInverse c (p z)
  let B := fun z => shiftedInverseDeriv c (p z)*D z
  have hbb : ∀ᵐ z ∂volume, ‖b z‖ ≤ 1/c := by
    filter_upwards [hp0] with z hz
    have hd : 0 < p z+c := by linarith
    have he : |b z| = p z/(c*(p z+c)) := by simp [b,shiftedInverse,abs_div,abs_of_nonneg hz,abs_of_pos (mul_pos hc hd)]
    rw [Real.norm_eq_abs,he]
    apply (div_le_iff₀ (mul_pos hc hd)).mpr
    have hid : 1/c*(c*(p z+c)) = p z+c := by field_simp
    rw [hid]; linarith
  have hub : Integrable (fun z => u z*b z) volume := hu.mul_bdd hbi.aestronglyMeasurable hbb
  have hUb : Integrable (fun z => U z*b z) volume := hU.mul_bdd hbi.aestronglyMeasurable hbb
  have hBm : AEStronglyMeasurable (fun z => shiftedInverseDeriv c (p z)) volume :=
    ae_real_div aestronglyMeasurable_const ((hp.aestronglyMeasurable.add_const c).pow 2)
  have huB : Integrable (fun z => u z*B z) volume := by
    have hh := huD.mul_bdd hBm (hp0.mono (fun z hz => (shiftedInverse_bounds c hc (p z) hz).2))
    convert hh using 1
    ext z; dsimp [B]; ring
  have hprod := weak_product_integrable u U b B hu hU hbi hBi hub huB hUb v hwu hbweak.2.2
  have hve : (fun z => u z/(p z+c)) =ᵐ[volume] (fun z => u z*b z+u z/c) := by
    filter_upwards [hp0] with z hz
    dsimp [b,shiftedInverse]
    have hd : p z+c ≠ 0 := ne_of_gt (by linarith)
    field_simp
    <;> ring
  have hge : (fun z => U z/(p z+c)-u z*D z/(p z+c)^2) =ᵐ[volume]
      (fun z => (U z*b z+u z*B z)+U z/c) := by
    filter_upwards [hp0] with z hz
    dsimp [b,B,shiftedInverse,shiftedInverseDeriv]
    have hd : p z+c ≠ 0 := ne_of_gt (by linarith)
    field_simp
    <;> ring
  have hvi : Integrable (fun z => u z/(p z+c)) volume := ((hub.add (hu.div_const c)).congr hve.symm)
  have hgi : Integrable (fun z => U z/(p z+c)-u z*D z/(p z+c)^2) volume :=
    (((hUb.add huB).add (hU.div_const c)).congr hge.symm)
  refine ⟨hvi.locallyIntegrable,hgi.locallyIntegrable,?_⟩
  intro φ
  have hgφ := smooth_test_value_integrable volume (fun z => U z*b z+u z*B z) (hUb.add huB) φ
  have hUφ := smooth_test_value_integrable volume (fun z => U z/c) (hU.div_const c) φ
  have hbdφ := smooth_test_derivative_integrable volume (fun z => u z*b z) hub v φ
  have hudφ := smooth_test_derivative_integrable volume (fun z => u z/c) (hu.div_const c) v φ
  have hleft : (∫ z, (U z/(p z+c)-u z*D z/(p z+c)^2)*φ z) =
      (∫ z, (U z*b z+u z*B z)*φ z)+(∫ z, (U z/c)*φ z) := by
    rw [← integral_add hgφ hUφ]
    apply integral_congr_ae
    filter_upwards [hge] with z hz
    rw [hz]; ring
  have hright : (∫ z, (u z/(p z+c))*smoothTestDerivative v φ z) =
      (∫ z, (u z*b z)*smoothTestDerivative v φ z)+(∫ z, (u z/c)*smoothTestDerivative v φ z) := by
    rw [← integral_add hbdφ hudφ]
    apply integral_congr_ae
    filter_upwards [hve] with z hz
    rw [hz]; ring
  have hconst : (∫ z, (U z/c)*φ z) = -(∫ z, (u z/c)*smoothTestDerivative v φ z) := by
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div,integral_div,hwu φ]
    ring
  rw [hleft,hright,hprod.2.2 φ,hconst]
  ring
end
end LSV
