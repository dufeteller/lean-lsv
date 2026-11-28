import LSV.PlanarPartialDerivativeContinuity
import LSV.SpatialAdjointJetExpansion
import LSV.SpatialC3IteratedBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048

namespace LSV
noncomputable section

local notation "Hessian" => (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)
local instance : NormedAddCommGroup Hessian := ContinuousLinearMap.toNormedAddCommGroup

/-- Joint regularity of the first partial Fréchet derivative, retaining
its linear-map codomain rather than a coordinate representation. -/
theorem contDiff_planar_partial_fderiv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : (ℝ × ℝ) × (ℝ × ℝ) → Y) {n m : ℕ∞ω}
    (hF : ContDiff ℝ n F) (hm : m+1 ≤ n) :
    ContDiff ℝ m (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      fderiv ℝ (fun x => F (x,p.2)) p.1) := by
  have hh : ContDiff ℝ n (Function.uncurry
      (fun (p : (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ) => F (x,p.2))) :=
    hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact hh.fderiv contDiff_fst hm

/-- A weighted moment may be differentiated under the integral when
its actual value and spatial derivative share an integrable envelope.
The weight itself need not be integrable or bounded. -/
theorem planar_weighted_profile_hasFDerivAt
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : (ℝ × ℝ) × (ℝ × ℝ) → Y) (hF : ContDiff ℝ 1 F)
    (w B : (ℝ × ℝ) → ℝ) (hw : Measurable w) (hB : Integrable B volume)
    (hv : ∀x z, |w z| * ‖F (x,z)‖ ≤ B z)
    (hd : ∀x z, |w z| * ‖fderiv ℝ (fun y => F (y,z)) x‖ ≤ B z) :
    ∀x : ℝ × ℝ,
      Integrable (fun z => w z • F (x,z)) volume ∧
      Integrable (fun z => w z • fderiv ℝ (fun y => F (y,z)) x) volume ∧
      HasFDerivAt (fun y => ∫z, w z • F (y,z))
        (∫z, w z • fderiv ℝ (fun y => F (y,z)) x) x := by
  have hdc : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      fderiv ℝ (fun x => F (x,p.2)) p.1) :=
    (contDiff_planar_partial_fderiv F hF (m:=0) (by norm_num)).continuous
  have hm (x : ℝ × ℝ) : AEStronglyMeasurable (fun z => w z • F (x,z)) volume :=
    hw.aestronglyMeasurable.smul
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hdm (x : ℝ × ℝ) : AEStronglyMeasurable
      (fun z => w z • fderiv ℝ (fun y => F (y,z)) x) volume :=
    hw.aestronglyMeasurable.smul
      (hdc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hi (x : ℝ × ℝ) : Integrable (fun z => w z • F (x,z)) volume :=
    hB.mono' (hm x) (ae_of_all _ (fun z => by
      simpa only [norm_smul, Real.norm_eq_abs] using hv x z))
  have hdi (x : ℝ × ℝ) : Integrable
      (fun z => w z • fderiv ℝ (fun y => F (y,z)) x) volume :=
    hB.mono' (hdm x) (ae_of_all _ (fun z => by
      simpa only [norm_smul, Real.norm_eq_abs] using hd x z))
  intro x
  refine ⟨hi x,hdi x,?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => w z • F (y,z))
    (F' := fun y z => w z • fderiv ℝ (fun u => F (u,z)) y)
    (bound := B) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall hm) (hi x) (hdm x)
    (ae_of_all _ (fun z y _ => by
      simpa only [norm_smul, Real.norm_eq_abs] using hd y z)) hB
  exact ae_of_all _ (fun z y _ =>
    (((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by norm_num)) y).hasFDerivAt.const_smul (w z))

/-- Both Fréchet differentiations of the weighted moment are justified
by one integrable envelope for the actual derivatives of orders 0, 1, 2. -/
theorem planar_weighted_profile_derivatives
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (w B : (ℝ × ℝ) → ℝ) (hw : Measurable w) (hB : Integrable B volume)
    (hb : ∀k : ℕ, k ≤ 2 → ∀x z,
      |w z| * ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖ ≤ B z) :
    ∀x : ℝ × ℝ,
      Integrable (fun z => w z * F (x,z)) volume ∧
      Integrable (fun z => w z • fderiv ℝ (fun y => F (y,z)) x) volume ∧
      Integrable (fun z => w z • fderiv ℝ (fderiv ℝ (fun y => F (y,z))) x) volume ∧
      HasFDerivAt (fun y => ∫z, w z * F (y,z))
        (∫z, w z • fderiv ℝ (fun y => F (y,z)) x) x ∧
      HasFDerivAt (fderiv ℝ (fun y => ∫z, w z * F (y,z)))
        (∫z, w z • fderiv ℝ (fderiv ℝ (fun y => F (y,z))) x) x := by
  have hv (x z : ℝ × ℝ) : |w z| * ‖F (x,z)‖ ≤ B z := by
    simpa only [norm_iteratedFDeriv_zero] using hb 0 (by norm_num) x z
  have hd (x z : ℝ × ℝ) : |w z| * ‖fderiv ℝ (fun y => F (y,z)) x‖ ≤ B z := by
    simpa only [norm_iteratedFDeriv_one] using hb 1 (by norm_num) x z
  have hfirst := planar_weighted_profile_hasFDerivAt F (hF.of_le (by norm_num)) w B hw hB hv hd
  let DF : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun p => fderiv ℝ (fun y => F (y,p.2)) p.1
  have hDF : ContDiff ℝ 1 DF := contDiff_planar_partial_fderiv F hF (by norm_num)
  have hsecond := planar_weighted_profile_hasFDerivAt DF hDF w B hw hB hd (by
    intro x z
    have hh := hb 2 (by norm_num) x z
    rw [spatial_norm_iteratedFDeriv_two] at hh
    exact hh)
  have hident : fderiv ℝ (fun y => ∫z, w z * F (y,z)) =
      fun x => ∫z, w z • fderiv ℝ (fun y => F (y,z)) x :=
    funext (fun x => (hfirst x).2.2.fderiv)
  intro x
  refine ⟨(hfirst x).1,(hfirst x).2.1,(hsecond x).2.1,(hfirst x).2.2,?_⟩
  rw [hident]
  exact (hsecond x).2.2

/-- Differentiating a first directional derivative is evaluation of the
actual derivative of the Fréchet derivative. Only pointwise differentiability
of that map is required. -/
theorem spatialDirectionalPartial_twice_eq_fderiv
    (f : (ℝ × ℝ) → ℝ) (x v u : ℝ × ℝ)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    spatialDirectionalPartial u (spatialDirectionalPartial v f) x =
      fderiv ℝ (fderiv ℝ f) x u v := by
  unfold spatialDirectionalPartial
  rw [fderiv_clm_apply hf (differentiableAt_const _)]
  simp

/-- The true first and repeated directional derivatives commute with
the weighted integral. This includes the five differential spatial jets
needed for the six Gaussian moments. -/
theorem planar_weighted_profile_directional_derivatives
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (w B : (ℝ × ℝ) → ℝ) (hw : Measurable w) (hB : Integrable B volume)
    (hb : ∀k : ℕ, k ≤ 2 → ∀x z,
      |w z| * ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖ ≤ B z)
    (v u x : ℝ × ℝ) :
    Integrable (fun z => w z * spatialDirectionalPartial v (fun y => F (y,z)) x) volume ∧
    Integrable (fun z => w z * spatialDirectionalPartial u
      (spatialDirectionalPartial v (fun y => F (y,z))) x) volume ∧
    spatialDirectionalPartial v (fun y => ∫z, w z * F (y,z)) x =
      ∫z, w z * spatialDirectionalPartial v (fun y => F (y,z)) x ∧
    spatialDirectionalPartial u (spatialDirectionalPartial v (fun y => ∫z, w z * F (y,z))) x =
      ∫z, w z * spatialDirectionalPartial u (spatialDirectionalPartial v (fun y => F (y,z))) x := by
  have hh := planar_weighted_profile_derivatives F hF w B hw hB hb x
  have hslice (z : ℝ × ℝ) : DifferentiableAt ℝ (fderiv ℝ (fun y => F (y,z))) x :=
    ((hF.comp (contDiff_id.prodMk contDiff_const)).fderiv_right
      (show (1:ℕ∞ω)+1 ≤ 3 by norm_num)).differentiable (by norm_num) x
  have hi1 := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hh.2.1
  let eval := ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) u
  have hi21 := eval.integrable_comp hh.2.2.1
  have hi2 := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hi21
  have he2 (z : ℝ × ℝ) := spatialDirectionalPartial_twice_eq_fderiv (fun y => F (y,z)) x v u (hslice z)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [spatialDirectionalPartial, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] using hi1
  · simpa only [he2, eval, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] using hi2
  · unfold spatialDirectionalPartial
    rw [hh.2.2.2.1.fderiv, ContinuousLinearMap.integral_apply hh.2.1 v]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])
  · rw [spatialDirectionalPartial_twice_eq_fderiv _ x v u hh.2.2.2.2.differentiableAt,
      hh.2.2.2.2.fderiv, ContinuousLinearMap.integral_apply hh.2.2.1 u]
    have hi21' : Integrable (fun z => (w z • fderiv ℝ (fderiv ℝ (fun y => F (y,z))) x) u)
        volume := hi21
    rw [ContinuousLinearMap.integral_apply hi21' v]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      dsimp only
      rw [he2 z]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])

end
end LSV
