import LSV.PlanarAdjointGaussianTaylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- The source Taylor remainder after translation, retaining the real
Fréchet derivatives rather than postulating an adjoint expansion. -/
def planarTaylorTranslationRemainder (f : (ℝ × ℝ) → ℝ)
    (v x : ℝ × ℝ) : ℝ :=
  f (x+v)-f x-fderiv ℝ f x v-planarSecondDifferential f x v v/2

theorem planarTaylorTranslationRemainder_integral (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiff ℝ 3 f) (v x : ℝ × ℝ) :
    planarTaylorTranslationRemainder f v x =
      (∫u in (0:ℝ)..1, (1-u)^2 *
        iteratedFDeriv ℝ 3 f (x+u • v) (fun _ => v))/2 := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f:=f) (x:=x) (y:=v) (n:=2) (fun _ _ => hf.contDiffAt)
  norm_num [Finset.sum_range_succ, iteratedFDeriv_two_apply,
    planarSecondDifferential, smul_eq_mul] at ht
  unfold planarTaylorTranslationRemainder planarSecondDifferential
  linarith

/-- A genuine strong L1 Taylor estimate. Translation invariance removes
the moving point in the remainder, so the only budget is the actual L1
norm of the third spatial derivative. The constant is nonoptimal. -/
theorem planarTaylorTranslationRemainder_L1 (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiff ℝ 3 f) (hi : Integrable (iteratedFDeriv ℝ 3 f) volume)
    (v : ℝ × ℝ) :
    Integrable (planarTaylorTranslationRemainder f v) volume ∧
    (∫x, |planarTaylorTranslationRemainder f v x|) ≤
      ‖v‖^3/2 * ∫x, ‖iteratedFDeriv ℝ 3 f x‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let J : ℝ × (ℝ × ℝ) → ℝ := fun w => ‖iteratedFDeriv ℝ 3 f (w.2+w.1 • v)‖
  let G : ℝ × (ℝ × ℝ) → ℝ := fun w => (1-w.1)^2 *
    iteratedFDeriv ℝ 3 f (w.2+w.1 • v) (fun _ => v)
  have hD : Continuous (iteratedFDeriv ℝ 3 f) :=
    hf.continuous_iteratedFDeriv (m:=3) (by norm_num)
  have hJc : Continuous J := by dsimp [J]; fun_prop
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hJi : Integrable J (μ.prod volume) := by
    apply (integrable_prod_iff hJc.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ (fun u => hi.norm.comp_add_right (u • v))
    · have he (u : ℝ) : (∫x, ‖J (u,x)‖) = ∫x, ‖iteratedFDeriv ℝ 3 f x‖ := by
        simp only [J, norm_norm]
        exact integral_add_right_eq_self (μ:= (volume : Measure (ℝ × ℝ)))
          (fun x => ‖iteratedFDeriv ℝ 3 f x‖) (u • v)
      simp_rw [he]
      exact integrable_const _
  have hbound : ∀ᵐw ∂μ.prod volume, ‖G w‖ ≤ ‖v‖^3 * J w := by
    have hu : ∀ᵐu ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (ν:= (volume : Measure (ℝ × ℝ)))).ae hu] with w hw
    have hc : |(1-w.1)^2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hw.1,hw.2]
    have hd := (iteratedFDeriv ℝ 3 f (w.2+w.1 • v)).le_opNorm (fun _ => v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
    calc
      ‖G w‖ = |(1-w.1)^2| * ‖iteratedFDeriv ℝ 3 f (w.2+w.1 • v) (fun _ => v)‖ := by
        simp only [G, norm_mul, Real.norm_eq_abs]
      _ ≤ 1 * (‖iteratedFDeriv ℝ 3 f (w.2+w.1 • v)‖ * ‖v‖^3) :=
        mul_le_mul hc hd (norm_nonneg _) zero_le_one
      _ = ‖v‖^3 * J w := by simp only [J]; ring
  have hGi : Integrable G (μ.prod volume) :=
    (hJi.const_mul (‖v‖^3)).mono' hGc.aestronglyMeasurable hbound
  have he (x : ℝ × ℝ) : planarTaylorTranslationRemainder f v x =
      (∫u, G (u,x) ∂μ)/2 := by
    rw [planarTaylorTranslationRemainder_integral f hf]
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hRi : Integrable (planarTaylorTranslationRemainder f v) volume := by
    have h := hGi.integral_prod_right.div_const 2
    simpa only [←he] using h
  refine ⟨hRi, ?_⟩
  have hp (x : ℝ × ℝ) : |planarTaylorTranslationRemainder f v x| ≤
      (∫u, ‖G (u,x)‖ ∂μ)/2 := by
    rw [he, abs_div]
    norm_num
    exact div_le_div_of_nonneg_right (by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => G (u,x)))
      (by norm_num)
  have hI := integral_mono hRi.abs (hGi.swap.integral_norm_prod_left.div_const 2) hp
  have hj : (∫w, J w ∂μ.prod volume) = ∫x, ‖iteratedFDeriv ℝ 3 f x‖ := by
    rw [integral_prod _ hJi]
    have hshift (u : ℝ) : (∫x : ℝ × ℝ, J (u,x)) = ∫x, ‖iteratedFDeriv ℝ 3 f x‖ :=
      integral_add_right_eq_self (μ:= (volume : Measure (ℝ × ℝ)))
        (fun x => ‖iteratedFDeriv ℝ 3 f x‖) (u • v)
    simp_rw [hshift]
    rw [integral_const]
    norm_num [μ, Measure.real, Real.volume_Ioc]
  have hGnorm := integral_mono_ae hGi.norm (hJi.const_mul (‖v‖^3)) hbound
  rw [integral_const_mul, hj] at hGnorm
  change (∫x, |planarTaylorTranslationRemainder f v x|) ≤
    ∫x, (∫u, ‖G (u,x)‖ ∂μ)/2 at hI
  rw [integral_div, ← integral_integral_swap hGi.norm, ← integral_prod _ hGi.norm] at hI
  exact hI.trans (by nlinarith)

/-- For the real Gaussian source profile, compact support of the source
weight supplies the integrability of its third derivative. Thus even
that integrability is not added as a premise to the Gaussian statement.
Uniform integration of the displayed budget in `z` is a separate task. -/
theorem planarAdjointGaussianSource_remainder_L1
    (ρ mx my a b c : (ℝ × ℝ) → ℝ)
    (hρ : ContDiff ℝ 3 ρ) (hρc : HasCompactSupport ρ)
    (hmx : ContDiff ℝ 3 mx) (hmy : ContDiff ℝ 3 my)
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (hc : ContDiff ℝ 3 c)
    (ha0 : ∀ x, a x ≠ 0) (hc0 : ∀ x, c x ≠ 0) (r : ℝ) (z : ℝ × ℝ) :
    Integrable (fun y => planarAdjointSourceRemainder
      (planarAdjointGaussianSource ρ mx my a b c) r y z) volume ∧
    (∫y, |planarAdjointSourceRemainder (planarAdjointGaussianSource ρ mx my a b c) r y z|) ≤
      |r|^3*‖z‖^3/2 * ∫x,
        ‖iteratedFDeriv ℝ 3 (fun w => planarAdjointGaussianSource ρ mx my a b c w z) x‖ := by
  let f : (ℝ × ℝ) → ℝ := fun x => planarAdjointGaussianSource ρ mx my a b c x z
  have hf : ContDiff ℝ 3 f :=
    planarAdjointGaussianSource_contDiff ρ mx my a b c hρ hmx hmy ha hb hc ha0 hc0 z
  have hfc : HasCompactSupport f := planarAdjointGaussianSource_hasCompactSupport _ _ _ _ _ _ hρc z
  have hi : Integrable (iteratedFDeriv ℝ 3 f) volume :=
    (hf.continuous_iteratedFDeriv (m:=3) (by norm_num)).integrable_of_hasCompactSupport
      (hfc.iteratedFDeriv 3)
  have h := planarTaylorTranslationRemainder_L1 f hf hi (-r • z)
  have he (y : ℝ × ℝ) : planarTaylorTranslationRemainder f (-r • z) y =
      planarAdjointSourceRemainder (planarAdjointGaussianSource ρ mx my a b c) r y z := by
    simp only [planarTaylorTranslationRemainder, planarAdjointSourceRemainder,
      planarSecondDifferential, map_smul, smul_apply, smul_eq_mul, neg_smul,
      map_neg, neg_apply, ←sub_eq_add_neg]
    dsimp only [f]
    ring
  rw [show planarTaylorTranslationRemainder f (-r • z) =
    (fun y => planarAdjointSourceRemainder (planarAdjointGaussianSource ρ mx my a b c) r y z)
      from funext he] at h
  simpa only [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow] using h

end
end LSV
