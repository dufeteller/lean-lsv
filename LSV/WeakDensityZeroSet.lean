import LSV.WeakRootComposition
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

def zeroProbeGradient (ε p D : ℝ) : ℝ := ε^((1 : ℝ)/2)*regularizedRootGradient (1/2) ε p D

theorem zeroProbeGradient_bound (ε p D : ℝ) (hε : 0 < ε) (hp : 0 ≤ p) :
    |zeroProbeGradient ε p D| ≤ |D|/2 := by
  have hh := Real.rpow_le_rpow_of_nonpos hε (by linarith : ε ≤ p+ε)
    (by norm_num : (1 : ℝ)/2-1 ≤ 0)
  have hc : ε^((1 : ℝ)/2)*ε^((1 : ℝ)/2-1) = 1 := by
    rw [← Real.rpow_add hε]
    norm_num
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hε.le ((1 : ℝ)/2))
  rw [hc] at hm
  dsimp [zeroProbeGradient,regularizedRootGradient]
  simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le ((1 : ℝ)/2)),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ p+ε) ((1 : ℝ)/2-1))]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg D)]

theorem zeroProbeGradient_tendsto (p D : ℝ) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => zeroProbeGradient (ε n) p D) atTop
      (𝓝 (if p=0 then D/2 else 0)) := by
  by_cases hp : p = 0
  · have he (n : ℕ) : zeroProbeGradient (ε n) p D = D/2 := by
      dsimp [zeroProbeGradient,regularizedRootGradient]
      rw [hp, zero_add]
      have hc : (ε n)^((1 : ℝ)/2)*(ε n)^((1 : ℝ)/2-1) = 1 := by
        rw [← Real.rpow_add (hε0 n)]
        norm_num
      calc
        (ε n)^((1 : ℝ)/2)*((1/2 : ℝ)*(ε n)^((1 : ℝ)/2-1)*D) =
            ((ε n)^((1 : ℝ)/2)*(ε n)^((1 : ℝ)/2-1))*(D/2) := by ring
        _ = D/2 := by rw [hc,one_mul]
    simpa only [he, if_pos hp] using (tendsto_const_nhds (x := D/2))
  · have hc := hε.rpow_const (p := (1 : ℝ)/2) (Or.inr (by norm_num))
    have hd := ((tendsto_const_nhds (x := p)).add hε).rpow_const
      (p := (1 : ℝ)/2-1) (Or.inl (by simpa using hp))
    have hh := hc.mul ((hd.const_mul ((1 : ℝ)/2)).mul_const D)
    simpa only [zero_add, add_zero, Real.zero_rpow (by norm_num : (1 : ℝ)/2 ≠ 0),
      zero_mul, if_neg hp, zeroProbeGradient,regularizedRootGradient] using hh

set_option maxHeartbeats 1600000 in
/-- Vanishing on the zero set is a THEOREM from weak differentiability and
nonnegativity, not an extra hypothesis in the final chain rule. -/
theorem weak_nonnegative_derivative_zero_set
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
      -(∫ z, p z*smoothTestDerivative v φ z)) :
    ∀ᵐ z ∂volume, p z=0 → D z=0 := by
  let Z := {z | p z=0}.indicator D
  have hZm : AEStronglyMeasurable Z volume := hD.aestronglyMeasurable.indicator₀
    (hp.aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const)
  have hZi : Integrable Z volume := by
    apply hD.abs.mono' hZm
    exact ae_of_all _ (fun z => by
      dsimp [Z]
      by_cases hz : p z=0
      · simp [Set.indicator_of_mem, hz, Real.norm_eq_abs]
      · simp [Set.indicator_of_notMem, hz, Real.norm_eq_abs, abs_nonneg])
  have htest (φ : smoothCompactTests) : (∫ z, Z z*φ z) = 0 := by
    let K := tsupport (φ : (ℝ × ℝ) → ℝ)
    let κ := volume.restrict K
    letI : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr φ.property.2.measure_lt_top.ne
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
    have hR := l1_test_integral_tendsto _ _ (smoothTestDerivative v φ) |B|
      (fun n => integrable_regularized_root p (1/2) (ε n) hp.restrict
        (hp0.filter_mono ae_restrict_le) (by norm_num) (by norm_num) (hε0 n) (hε1 n))
      (integrable_density_root p (1/2) hp.restrict (hp0.filter_mono ae_restrict_le) (by norm_num) (by norm_num))
      hdivs.continuous.aestronglyMeasurable (abs_nonneg B)
      (ae_of_all _ (fun z => (hB z).trans (le_abs_self B)))
      (regularizedRoot_L1 (μ := κ) p (1/2) hp.restrict (hp0.filter_mono ae_restrict_le)
        (by norm_num) (by norm_num) ε hε0 hε1 hε)
    have hRg : Tendsto (fun n => ∫ z, regularizedRoot (1/2) (ε n) (p z)*smoothTestDerivative v φ z)
        atTop (𝓝 (∫ z, (p z)^((1 : ℝ)/2)*smoothTestDerivative v φ z)) := by
      simpa only [κ,K,smooth_test_derivative_integral_restrict] using hR
    have hGm (n : ℕ) : AEStronglyMeasurable (fun z => zeroProbeGradient (ε n) (p z) (D z)*φ z) volume :=
      ((integrable_regularized_gradient p D (1/2) (ε n) (by norm_num) (by norm_num) (hε0 n)
        hp.aestronglyMeasurable hp0 hD).aestronglyMeasurable.const_mul ((ε n)^((1 : ℝ)/2))).mul
          φ.property.1.continuous.aestronglyMeasurable
    have hGt := tendsto_integral_of_dominated_convergence (μ := volume)
      (f := fun z => (Z z/2)*φ z) (fun z => |D z| * |C|/2) hGm
      ((hD.abs.mul_const |C|).div_const 2)
      (fun n => by
        filter_upwards [hp0] with z hz
        rw [Real.norm_eq_abs,abs_mul]
        have h1 := zeroProbeGradient_bound (ε n) (p z) (D z) (hε0 n) hz
        have h2 : |φ z| ≤ |C| := (hC z).trans (le_abs_self C)
        have hh := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : 0 ≤ |D z|/2)
        nlinarith)
      (ae_of_all _ (fun z => by
        have hh := (zeroProbeGradient_tendsto (p z) (D z) ε hε0 hε).mul_const (φ z)
        by_cases hz : p z=0
        · simpa [Z,hz] using hh
        · simpa [Z,hz] using hh))
    have hscale := (hε.rpow_const (p := (1 : ℝ)/2) (Or.inr (by norm_num))).mul hRg
    have hscale0 : Tendsto (fun n => -((ε n)^((1 : ℝ)/2)*(∫ z,
        regularizedRoot (1/2) (ε n) (p z)*smoothTestDerivative v φ z))) atTop (𝓝 0) := by
      simpa using hscale.neg
    have he (n : ℕ) : (∫ z, zeroProbeGradient (ε n) (p z) (D z)*φ z) =
        -((ε n)^((1 : ℝ)/2)*(∫ z, regularizedRoot (1/2) (ε n) (p z)*smoothTestDerivative v φ z)) := by
      have hh := weak_regularized_root_chain p D hp hD hp0 v hweak (1/2) (ε n)
        (by norm_num) (by norm_num) (hε0 n) (hε1 n) φ
      have hf : (fun z => zeroProbeGradient (ε n) (p z) (D z)*φ z) =
          (fun z => (ε n)^((1 : ℝ)/2)*(regularizedRootGradient (1/2) (ε n) (p z) (D z)*φ z)) := by
        ext z; dsimp [zeroProbeGradient]; ring
      rw [hf,integral_const_mul,hh]
      ring
    have het : (fun n => ∫ z, zeroProbeGradient (ε n) (p z) (D z)*φ z) =
        (fun n => -((ε n)^((1 : ℝ)/2)*(∫ z, regularizedRoot (1/2) (ε n) (p z)*smoothTestDerivative v φ z))) := funext he
    rw [het] at hGt
    have hh := tendsto_nhds_unique hGt hscale0
    have heq : (fun z => (Z z/2)*φ z) = (fun z => (1/2 : ℝ)*(Z z*φ z)) := by ext z; ring
    rw [heq,integral_const_mul] at hh
    linarith
  have hZzero : ∀ᵐ z ∂volume, Z z=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hZi.locallyIntegrable
    intro g hg hk
    have hh := htest ⟨g,hg,hk⟩
    simpa only [smul_eq_mul,mul_comm] using hh
  filter_upwards [hZzero] with z hz hpz
  simpa [Z,hpz] using hz
end
end LSV
