import LSV.ClosedWeakRootChain
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Mean value bound derived from the actual scalar derivative. -/
theorem scalar_derivative_lipschitz (f f' : ℝ → ℝ) (C : ℝ)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, |f' s| ≤ C) (s t : ℝ) :
    |f s-f t| ≤ C*|s-t| := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := (Set.univ : Set ℝ)) (f := f) (𝕜 := ℝ)
    (fun x _ => (hf x).differentiableAt)
    (fun x _ => by simpa only [(hf x).deriv,Real.norm_eq_abs] using hb x)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs] using hh

/-- Actual integration by parts for a scalar C1 composition of a smooth
auxiliary function. Smoothness of the scalar map beyond C1 is not needed. -/
theorem smooth_scalar_composition_identity
    (p : (ℝ × ℝ) → ℝ) (hp : ContDiff ℝ ∞ p)
    (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hfc : Continuous f')
    (v : ℝ × ℝ) (φ : smoothCompactTests) :
    (∫ z, (f' (p z)*fderiv ℝ p z v)*φ z) =
      -(∫ z, f (p z)*smoothTestDerivative v φ z) := by
  have hfd (z : ℝ × ℝ) := (hf (p z)).comp_hasFDerivAt z
    (hp.differentiable (by simp) z).hasFDerivAt
  have hd (z : ℝ × ℝ) : fderiv ℝ (fun z => f (p z)) z v = f' (p z)*fderiv ℝ p z v := by
    have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) (hfd z).fderiv
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm,Function.comp_def] using he
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun s => (hf s).continuousAt)
  have hpc : Continuous (fun z => fderiv ℝ p z v) :=
    ((hp.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).continuous
  have hdc : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).continuous
  have hi1 : Integrable (fun z => fderiv ℝ (fun z => f (p z)) z v*φ z) volume := by
    simp_rw [hd]
    exact (((hfc.comp hp.continuous).mul hpc).mul φ.property.1.continuous).integrable_of_hasCompactSupport φ.property.2.mul_left
  have hi2 : Integrable (fun z => f (p z)*fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v) volume :=
    ((hcont.comp hp.continuous).mul hdc).integrable_of_hasCompactSupport
      (φ.property.2.fderiv_apply ℝ v).mul_left
  have hi3 : Integrable (fun z => f (p z)*φ z) volume :=
    ((hcont.comp hp.continuous).mul φ.property.1.continuous).integrable_of_hasCompactSupport φ.property.2.mul_left
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun z _ => (hfd z).differentiableAt) (fun z _ => φ.property.1.differentiable (by simp) z)
  simp_rw [hd] at hh
  change (∫ z, f (p z)*smoothTestDerivative v φ z) =
    -(∫ z, (f' (p z)*fderiv ℝ p z v)*φ z) at hh
  linarith

set_option maxHeartbeats 1400000 in
/-- C1 weak scalar composition, proved by the constructed mollification.
Only the original weak derivative is supplied. No sign assumption on p,
no prescribed nonlinear identity and no bound on p are inputs. The bounded
scalar derivative is an auxiliary cutoff-map property, not a model assumption. -/
theorem weak_scalar_composition
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hfc : Continuous f')
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, |f' s| ≤ C) :
    ∀ φ : smoothCompactTests, (∫ z, (f' (p z)*D z)*φ z) =
      -(∫ z, f (p z)*smoothTestDerivative v φ z) := by
  intro φ
  let K := tsupport (φ : (ℝ × ℝ) → ℝ)
  let κ := volume.restrict K
  letI : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr φ.property.2.measure_lt_top.ne
  let pn := fun n => lsvMollify n p
  let Dn := fun n => lsvMollify n D
  have hpni (n : ℕ) : Integrable (pn n) κ := (lsvMollify_integrable n p hp).restrict
  have hDni (n : ℕ) : Integrable (Dn n) κ := (lsvMollify_integrable n D hD).restrict
  have hpt := (lsvMollify_ae_tendsto p hp).filter_mono (show ae κ ≤ ae volume from ae_restrict_le)
  have hDL1 := L1_tendsto_restrict _ _ (fun n => lsvMollify_integrable n D hD) hD (lsvMollify_L1 D hD) K
  have hpL1 := L1_tendsto_restrict _ _ (fun n => lsvMollify_integrable n p hp) hp (lsvMollify_L1 p hp) K
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun s => (hf s).continuousAt)
  have hfi (g : (ℝ × ℝ) → ℝ) (hg : Integrable g κ) : Integrable (fun z => f (g z)) κ := by
    apply ((hg.abs.const_mul C).add (integrable_const |f 0|)).mono'
      (hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    exact ae_of_all _ (fun z => by
      have hh := scalar_derivative_lipschitz f f' C hf hb (g z) 0
      simp only [sub_zero] at hh
      simp only [Real.norm_eq_abs,Pi.add_apply]
      have ht := abs_add_le (f (g z)-f 0) (f 0)
      rw [sub_add_cancel] at ht
      exact ht.trans (add_le_add hh le_rfl))
  have hfL1 : Tendsto (fun n => ∫ z, |f (pn n z)-f (p z)| ∂κ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _))
      (fun n => ?_) (by simpa using hpL1.const_mul C)
    rw [← integral_const_mul]
    exact integral_mono ((hfi _ (hpni n)).sub (hfi _ hp.restrict)).abs
      (((hpni n).sub hp.restrict).abs.const_mul C)
      (fun z => scalar_derivative_lipschitz f f' C hf hb _ _)
  have hg := bounded_multiplier_L1 Dn (fun n z => f' (pn n z)) D (fun z => f' (p z)) C
    hDni hD.restrict (fun n => hfc.comp_aestronglyMeasurable (hpni n).aestronglyMeasurable)
    (hfc.comp_aestronglyMeasurable hp.restrict.aestronglyMeasurable) hC
    (fun n => ae_of_all _ (fun z => hb _))
    (hpt.mono (fun z hz => (hfc.tendsto _).comp hz)) hDL1
  obtain ⟨B,hB⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hdivc : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).continuous
  obtain ⟨A,hA⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hdivc
  have ht1 := l1_test_integral_tendsto _ _ φ |B|
    (fun n => (hDni n).bdd_mul (hfc.comp_aestronglyMeasurable (hpni n).aestronglyMeasurable)
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hb (pn n z)))) hg.1
    φ.property.1.continuous.aestronglyMeasurable (abs_nonneg _)
    (ae_of_all _ (fun z => (hB z).trans (le_abs_self _))) hg.2
  have ht2 := (l1_test_integral_tendsto _ _ (smoothTestDerivative v φ) |A|
    (fun n => hfi _ (hpni n)) (hfi _ hp.restrict) hdivc.aestronglyMeasurable (abs_nonneg _)
    (ae_of_all _ (fun z => (hA z).trans (le_abs_self _))) hfL1).neg
  have he (n : ℕ) : (∫ z, (f' (pn n z)*Dn n z)*φ z ∂κ) =
      -(∫ z, f (pn n z)*smoothTestDerivative v φ z ∂κ) := by
    have hh := smooth_scalar_composition_identity (pn n) (lsvMollify_smooth n p hp) f f' hf hfc v φ
    have hd (z : ℝ × ℝ) : fderiv ℝ (pn n) z v = Dn n z := weak_derivative_mollify p D hp v hweak n z
    simp_rw [hd] at hh
    change (∫ z in K, (f' (pn n z)*Dn n z)*φ z) = -(∫ z in K, f (pn n z)*smoothTestDerivative v φ z)
    rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict]
    exact hh
  rw [show (fun n => ∫ z, (f' (pn n z)*Dn n z)*φ z ∂κ) =
    (fun n => -(∫ z, f (pn n z)*smoothTestDerivative v φ z ∂κ)) from funext he] at ht1
  have hh := tendsto_nhds_unique ht1 ht2
  change (∫ z in K, (f' (p z)*D z)*φ z) = -(∫ z in K, f (p z)*smoothTestDerivative v φ z) at hh
  rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict] at hh
  exact hh
/-- Testing an L1 field against a compact smooth function is integrable. -/
theorem smooth_test_value_integrable (μ : Measure (ℝ × ℝ))
    (p : (ℝ × ℝ) → ℝ) (hp : Integrable p μ) (φ : smoothCompactTests) :
    Integrable (fun z => p z*φ z) μ := by
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  exact hp.mul_bdd φ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
end
end LSV
