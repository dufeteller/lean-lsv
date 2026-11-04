import LSV.WeakMollification
import LSV.RegularizedCompositionLimits
import LSV.SmoothRootChain
import LSV.RootGradientMoments

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Localize a tested integral without taking a derivative across a boundary. -/
theorem smooth_test_integral_restrict (F : (ℝ × ℝ) → ℝ) (φ : smoothCompactTests) :
    (∫ z in tsupport (φ : (ℝ × ℝ) → ℝ), F z*φ z) = ∫ z, F z*φ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hφ : φ z = 0 := Function.notMem_support.mp (fun h => hz (subset_closure h))
  simp [hφ]

theorem smooth_test_derivative_integral_restrict (F : (ℝ × ℝ) → ℝ)
    (v : ℝ × ℝ) (φ : smoothCompactTests) :
    (∫ z in tsupport (φ : (ℝ × ℝ) → ℝ), F z*smoothTestDerivative v φ z) =
      ∫ z, F z*smoothTestDerivative v φ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  change F z*(fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v) = 0
  rw [fderiv_of_notMem_tsupport ℝ hz]
  simp

set_option maxHeartbeats 1200000 in
/-- The previously missing composition step. The density has only an L¹ weak
 directional derivative. The approximants are constructed by convolution,
 their derivatives identified by the ORIGINAL weak identity, and both
 nonlinear terms passed in L¹ locally. No regularized identity is a premise. -/
theorem weak_regularized_root_chain
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
      -(∫ z, p z*smoothTestDerivative v φ z))
    (α ε : ℝ) (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ φ : smoothCompactTests,
      (∫ z, regularizedRootGradient α ε (p z) (D z)*φ z) =
        -(∫ z, regularizedRoot α ε (p z)*smoothTestDerivative v φ z) := by
  intro φ
  let K := tsupport (φ : (ℝ × ℝ) → ℝ)
  let κ := volume.restrict K
  letI : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr φ.property.2.measure_lt_top.ne
  let pn := fun n => lsvMollify n p
  let Dn := fun n => lsvMollify n D
  have hpni (n : ℕ) : Integrable (pn n) κ := (lsvMollify_integrable n p hp).restrict
  have hDni (n : ℕ) : Integrable (Dn n) κ := (lsvMollify_integrable n D hD).restrict
  have hpκ : Integrable p κ := hp.restrict
  have hDκ : Integrable D κ := hD.restrict
  have hpn0 (n : ℕ) : ∀ᵐ z ∂κ, 0 ≤ pn n z := ae_of_all _ (lsvMollify_nonneg n p hp0)
  have hp0κ : ∀ᵐ z ∂κ, 0 ≤ p z := hp0.filter_mono ae_restrict_le
  have hpt : ∀ᵐ z ∂κ, Tendsto (fun n => pn n z) atTop (𝓝 (p z)) :=
    (lsvMollify_ae_tendsto p hp).filter_mono ae_restrict_le
  have hpL1 : Tendsto (fun n => ∫ z, |pn n z-p z| ∂κ) atTop (𝓝 0) :=
    L1_tendsto_restrict _ _ (fun n => lsvMollify_integrable n p hp) hp (lsvMollify_L1 p hp) K
  have hDL1 : Tendsto (fun n => ∫ z, |Dn n z-D z| ∂κ) atTop (𝓝 0) :=
    L1_tendsto_restrict _ _ (fun n => lsvMollify_integrable n D hD) hD (lsvMollify_L1 D hD) K
  have hroot := regularized_root_stability_L1 pn p α ε hα hα1.le hε hε1
    hpni hpκ hpn0 hp0κ hpt hpL1
  have hgrad := regularized_gradient_stability_L1 pn Dn p D α ε hα hα1 hε
    (fun n => (hpni n).aestronglyMeasurable) hpκ.aestronglyMeasurable hDni hDκ hpn0 hp0κ hpt hDL1
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hdivs : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨B,hB⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hdivs.continuous
  have ht1 := l1_test_integral_tendsto _ _ φ |C|
    (fun n => integrable_regularized_gradient (pn n) (Dn n) α ε hα hα1 hε
      (hpni n).aestronglyMeasurable (hpn0 n) (hDni n)) hgrad.1
    φ.property.1.continuous.aestronglyMeasurable (abs_nonneg C)
    (ae_of_all _ (fun z => (hC z).trans (le_abs_self C))) hgrad.2
  have ht2 := (l1_test_integral_tendsto _ _ (smoothTestDerivative v φ) |B|
    (fun n => integrable_regularized_root (pn n) α ε (hpni n) (hpn0 n) hα.le hα1.le hε hε1)
    (integrable_regularized_root p α ε hpκ hp0κ hα.le hα1.le hε hε1)
    hdivs.continuous.aestronglyMeasurable (abs_nonneg B)
    (ae_of_all _ (fun z => (hB z).trans (le_abs_self B))) hroot).neg
  have he (n : ℕ) : (∫ z, regularizedRootGradient α ε (pn n z) (Dn n z)*φ z ∂κ) =
      -(∫ z, regularizedRoot α ε (pn n z)*smoothTestDerivative v φ z ∂κ) := by
    have hh := smooth_regularized_root_weak_identity (pn n) (lsvMollify_smooth n p hp)
      (lsvMollify_nonneg n p hp0) α ε hα hε v φ
    have hd (z : ℝ × ℝ) : fderiv ℝ (pn n) z v = Dn n z :=
      weak_derivative_mollify p D hp v hweak n z
    simp_rw [hd] at hh
    change (∫ z in K, regularizedRootGradient α ε (pn n z) (Dn n z)*φ z) =
      -(∫ z in K, regularizedRoot α ε (pn n z)*smoothTestDerivative v φ z)
    rw [smooth_test_integral_restrict, smooth_test_derivative_integral_restrict]
    exact hh
  have hefun : (fun n => ∫ z, regularizedRootGradient α ε (pn n z) (Dn n z)*φ z ∂κ) =
      (fun n => -(∫ z, regularizedRoot α ε (pn n z)*smoothTestDerivative v φ z ∂κ)) := funext he
  rw [hefun] at ht1
  have hh := tendsto_nhds_unique ht1 ht2
  change (∫ z in K, regularizedRootGradient α ε (p z) (D z)*φ z) =
    -(∫ z in K, regularizedRoot α ε (p z)*smoothTestDerivative v φ z) at hh
  rw [smooth_test_integral_restrict, smooth_test_derivative_integral_restrict] at hh
  exact hh
set_option maxHeartbeats 1200000 in
/-- Complete weak root chain rule on R². The L¹ density/weak derivative,
zero-set property, and candidate r-moment are precisely the estimates already
supplied by the book's dissipation argument. No regularized weak identity,
smooth approximation sequence, or strict positivity of p is a premise. -/
theorem weak_density_root_chain_any_exponent
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hzero : ∀ᵐ z ∂volume, p z = 0 → D z = 0) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
      -(∫ z, p z*smoothTestDerivative v φ z))
    (r : ℝ) (hr : 1 < r)
    (hGr : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume) :
    Integrable (fun z => |(p z)^(1/r)|^r) volume ∧
      ∀ φ : smoothCompactTests,
        (∫ z, rootGradient (1/r) (p z) (D z)*φ z) =
          -(∫ z, (p z)^(1/r)*smoothTestDerivative v φ z) := by
  have hr0 : 0 < r := by linarith
  have hα : 0 < 1/r := one_div_pos.mpr hr0
  have hα1 : 1/r < 1 := (div_lt_one hr0).mpr hr
  refine ⟨?_,fun φ => ?_⟩
  · apply hp.congr
    filter_upwards [hp0] with z hz
    rw [abs_of_nonneg (Real.rpow_nonneg hz (1/r)), ← Real.rpow_mul hz]
    have he : (1/r)*r = 1 := div_mul_cancel₀ 1 (by linarith : r ≠ 0)
    rw [he, Real.rpow_one]
  · let K := tsupport (φ : (ℝ × ℝ) → ℝ)
    let κ := volume.restrict K
    letI : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr φ.property.2.measure_lt_top.ne
    have hpκ : Integrable p κ := hp.restrict
    have hDκ : Integrable D κ := hD.restrict
    have hp0κ : ∀ᵐ z ∂κ, 0 ≤ p z := hp0.filter_mono ae_restrict_le
    have hzκ : ∀ᵐ z ∂κ, p z = 0 → D z = 0 := hzero.filter_mono ae_restrict_le
    have hGm : AEStronglyMeasurable (fun z => rootGradient (1/r) (p z) (D z)) κ :=
      ((hpκ.aemeasurable.pow_const (1/r-1)).aestronglyMeasurable.const_mul (1/r)).mul hDκ.aestronglyMeasurable
    have hGi : Integrable (fun z => rootGradient (1/r) (p z) (D z)) κ :=
      integrable_of_abs_rpow _ r hr.le hGm hGr.restrict
    let ε := fun n : ℕ => 1/((n : ℝ)+1)
    have hε0 (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    have hε1 (n : ℕ) : ε n ≤ 1 := by
      dsimp [ε]
      apply (div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
    have hdivs : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
      (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
    obtain ⟨B,hB⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hdivs.continuous
    have hh := regularized_root_test_limit p D φ (smoothTestDerivative v φ) (1/r)
      hpκ hDκ.aestronglyMeasurable hp0κ hzκ hα hα1 hGi
      φ.property.1.continuous.aestronglyMeasurable hdivs.continuous.aestronglyMeasurable
      |C| |B| (abs_nonneg C) (abs_nonneg B)
      (ae_of_all _ (fun z => (hC z).trans (le_abs_self C)))
      (ae_of_all _ (fun z => (hB z).trans (le_abs_self B))) ε hε0 hε1 hε
      (fun n => by
        change (∫ z in K, regularizedRootGradient (1/r) (ε n) (p z) (D z)*φ z) =
          -(∫ z in K, regularizedRoot (1/r) (ε n) (p z)*smoothTestDerivative v φ z)
        rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict]
        exact weak_regularized_root_chain p D hp hD hp0 v hweak (1/r) (ε n) hα hα1 (hε0 n) (hε1 n) φ)
    change (∫ z in K, rootGradient (1/r) (p z) (D z)*φ z) =
      -(∫ z in K, (p z)^(1/r)*smoothTestDerivative v φ z) at hh
    rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict] at hh
    exact hh

/-- Compatibility form retaining the book's strict gradient-estimate range.
The underlying chain rule itself only needs r>1 and its supplied moment. -/
theorem weak_density_root_chain
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hzero : ∀ᵐ z ∂volume, p z = 0 → D z = 0) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (r : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (hGr : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume) :
    Integrable (fun z => |(p z)^(1/r)|^r) volume ∧
      ∀ φ : smoothCompactTests, (∫ z, rootGradient (1/r) (p z) (D z)*φ z) =
        -(∫ z, (p z)^(1/r)*smoothTestDerivative v φ z) :=
  weak_density_root_chain_any_exponent p D hp hD hp0 hzero v hweak r hr hGr
end
end LSV
