import LSV.LocalWeakComposition

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

def inverseRegularization (ε s : ℝ) : ℝ := s/(s^2+ε)
def inverseRegularizationDeriv (ε s : ℝ) : ℝ := (ε-s^2)/(s^2+ε)^2

theorem inverseRegularization_hasDerivAt (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (inverseRegularization ε) (inverseRegularizationDeriv ε s) s := by
  have hd : s^2+ε ≠ 0 := ne_of_gt (by positivity)
  convert (hasDerivAt_id s).div (((hasDerivAt_id s).pow 2).add_const ε) hd using 1
  · ext x; rfl
  · dsimp [inverseRegularizationDeriv]; field_simp; ring

theorem inverseRegularizationDeriv_continuous (ε : ℝ) (hε : 0 < ε) :
    Continuous (inverseRegularizationDeriv ε) := by
  exact (continuous_const.sub (continuous_id.pow 2)).div
    (((continuous_id.pow 2).add_const ε).pow 2)
    (fun s => ne_of_gt (sq_pos_of_pos (by positivity)))

theorem inverseRegularizationDeriv_bound (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    |inverseRegularizationDeriv ε s| ≤ 1/ε := by
  have hd : 0 < s^2+ε := by positivity
  have ha : |ε-s^2| ≤ s^2+ε := abs_le.mpr ⟨by nlinarith [sq_nonneg s],by nlinarith [sq_nonneg s]⟩
  have habs : |(s^2+ε)^2| = (s^2+ε)^2 := abs_of_nonneg (sq_nonneg _)
  rw [inverseRegularizationDeriv,abs_div,habs]
  have h1 := div_le_div_of_nonneg_right ha (sq_pos_of_pos hd).le
  have he : (s^2+ε)/(s^2+ε)^2 = 1/(s^2+ε) := by field_simp <;> ring
  rw [he] at h1
  exact h1.trans (div_le_div_of_nonneg_left zero_le_one hε (by nlinarith [sq_nonneg s]))

theorem inverseRegularization_weighted_bounds (ε : ℝ) (hε : 0 < ε) (s : ℝ) (hs : s ≠ 0) :
    |inverseRegularization ε s| ≤ |s⁻¹| ∧
      |inverseRegularizationDeriv ε s| ≤ 1/s^2 := by
  have hd : 0 < s^2+ε := by positivity
  have hs2 : 0 < s^2 := sq_pos_of_ne_zero hs
  constructor
  · have he : |s|/s^2 = |s⁻¹| := by
      rw [← sq_abs,abs_inv]
      have ha : |s| ≠ 0 := abs_ne_zero.mpr hs
      field_simp
    have hh := div_le_div_of_nonneg_left (abs_nonneg s) hs2 (by linarith : s^2 ≤ s^2+ε)
    simpa only [inverseRegularization,abs_div,abs_of_pos hd,he] using hh
  · have ha : |ε-s^2| ≤ s^2+ε := abs_le.mpr ⟨by nlinarith [sq_nonneg s],by nlinarith [sq_nonneg s]⟩
    have habs : |(s^2+ε)^2| = (s^2+ε)^2 := abs_of_nonneg (sq_nonneg _)
    rw [inverseRegularizationDeriv,abs_div,habs]
    have h1 := div_le_div_of_nonneg_right ha (sq_pos_of_pos hd).le
    have he : (s^2+ε)/(s^2+ε)^2 = 1/(s^2+ε) := by field_simp <;> ring
    rw [he] at h1
    exact h1.trans (div_le_div_of_nonneg_left zero_le_one hs2 (by linarith : s^2 ≤ s^2+ε))

theorem inverseRegularization_tendsto (s : ℝ) (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => inverseRegularization (1/((n:ℝ)+1)) s) atTop (𝓝 s⁻¹) := by
  have ht := (tendsto_const_nhds (x := s) (f := atTop)).div
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    (by simpa using pow_ne_zero 2 hs : s^2+0 ≠ 0)
  change Tendsto (fun n : ℕ => s/(s^2+1/((n:ℝ)+1))) atTop (𝓝 (s/(s^2+0))) at ht
  have he : s/(s^2+0) = s⁻¹ := by field_simp <;> ring
  simpa only [inverseRegularization,he] using ht

theorem inverseRegularizationDeriv_tendsto (s : ℝ) (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => inverseRegularizationDeriv (1/((n:ℝ)+1)) s) atTop (𝓝 (-1/s^2)) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.sub_const (s^2)).div
    ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2)
    (by simpa using pow_ne_zero 4 hs : (s^2+0)^2 ≠ 0)
  change Tendsto (fun n : ℕ => (1/((n:ℝ)+1)-s^2)/(s^2+1/((n:ℝ)+1))^2)
    atTop (𝓝 ((0-s^2)/(s^2+0)^2)) at ht
  have he : (0-s^2)/(s^2+0)^2 = -1/s^2 := by field_simp <;> ring
  simpa only [inverseRegularizationDeriv,he] using ht

set_option maxHeartbeats 1800000 in
/-- Weak inverse WITHOUT a uniform or local positive lower bound. The
only inverse requirements are the actual local integrability of 1/M and
DM/M². The rational regularizations are C1 with bounded derivatives and
are passed to the inverse under exactly those weighted integrabilities. -/
theorem local_weak_inverse
    (M D : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) (hw : HasWeakDirectionalDerivative M D v)
    (hnz : ∀ᵐ z ∂volume, M z ≠ 0)
    (hi : LocallyIntegrable (fun z => (M z)⁻¹) volume)
    (hDi : LocallyIntegrable (fun z => D z/(M z)^2) volume) :
    HasWeakDirectionalDerivative (fun z => (M z)⁻¹) (fun z => -(D z/(M z)^2)) v := by
  refine ⟨hi,hDi.neg,?_⟩
  intro φ
  let K := tsupport (φ : (ℝ × ℝ) → ℝ)
  let κ := volume.restrict K
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hMnz : ∀ᵐ z ∂κ, M z ≠ 0 := hnz.filter_mono ae_restrict_le
  have hMm := (hw.1.integrableOn_isCompact φ.property.2).aestronglyMeasurable
  have hDm := (hw.2.1.integrableOn_isCompact φ.property.2).aestronglyMeasurable
  have hfn (n : ℕ) : AEStronglyMeasurable (fun z => inverseRegularization (ε n) (M z)) κ :=
    (continuous_iff_continuousAt.mpr (fun s => (inverseRegularization_hasDerivAt (ε n) (hε n) s).continuousAt)).comp_aestronglyMeasurable hMm
  have hgn (n : ℕ) : AEStronglyMeasurable (fun z => inverseRegularizationDeriv (ε n) (M z)*D z) κ :=
    ((inverseRegularizationDeriv_continuous (ε n) (hε n)).comp_aestronglyMeasurable hMm).mul hDm
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hδc : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const).continuous
  obtain ⟨B,hB⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hδc
  have ht1 := dominated_test_tendsto (μ := κ)
    (fun n z => inverseRegularizationDeriv (ε n) (M z)*D z)
    (fun z => -(D z/(M z)^2)) (fun z => |D z/(M z)^2|) φ hgn
    (hDi.integrableOn_isCompact φ.property.2).abs
    (fun n => hMnz.mono (fun z hz => by
      have hh := mul_le_mul_of_nonneg_right (inverseRegularization_weighted_bounds (ε n) (hε n) (M z) hz).2 (abs_nonneg (D z))
      have habs : |(M z)^2| = (M z)^2 := abs_of_nonneg (sq_nonneg _)
      simpa only [abs_mul,abs_div,habs,abs_inv,abs_of_nonneg (sq_nonneg (M z)),div_eq_mul_inv,one_mul,mul_one,mul_comm] using hh))
    (hMnz.mono (fun z hz => by
      have hh := (inverseRegularizationDeriv_tendsto (M z) hz).mul_const (D z)
      simpa [ε,neg_div,neg_mul,one_div,mul_comm,div_eq_mul_inv,mul_neg] using hh))
    φ.property.1.continuous.aestronglyMeasurable (abs C) (abs_nonneg _)
    (ae_of_all _ (fun z => (hC z).trans (le_abs_self _)))
  have ht2 := (dominated_test_tendsto (μ := κ)
    (fun n z => inverseRegularization (ε n) (M z)) (fun z => (M z)⁻¹) (fun z => |(M z)⁻¹|)
    (smoothTestDerivative v φ) hfn (hi.integrableOn_isCompact φ.property.2).abs
    (fun n => hMnz.mono (fun z hz => (inverseRegularization_weighted_bounds (ε n) (hε n) (M z) hz).1))
    (hMnz.mono (fun z hz => inverseRegularization_tendsto (M z) hz))
    hδc.aestronglyMeasurable |B| (abs_nonneg _) (ae_of_all _ (fun z => (hB z).trans (le_abs_self _)))).neg
  have he (n : ℕ) : (∫ z, (inverseRegularizationDeriv (ε n) (M z)*D z)*φ z ∂κ) =
      -(∫ z, inverseRegularization (ε n) (M z)*smoothTestDerivative v φ z ∂κ) := by
    have hh := (local_weak_scalar_composition M D v hw (inverseRegularization (ε n))
      (inverseRegularizationDeriv (ε n)) (inverseRegularization_hasDerivAt (ε n) (hε n))
      (inverseRegularizationDeriv_continuous (ε n) (hε n)) (1/ε n) (by positivity)
      (inverseRegularizationDeriv_bound (ε n) (hε n))).2.2 φ
    change (∫ z in K, (inverseRegularizationDeriv (ε n) (M z)*D z)*φ z) =
      -(∫ z in K, inverseRegularization (ε n) (M z)*smoothTestDerivative v φ z)
    rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict]
    exact hh
  rw [show (fun n => ∫ z, (inverseRegularizationDeriv (ε n) (M z)*D z)*φ z ∂κ) =
    (fun n => -(∫ z, inverseRegularization (ε n) (M z)*smoothTestDerivative v φ z ∂κ)) from funext he] at ht1
  have hh := tendsto_nhds_unique ht1 ht2
  change (∫ z in K, (-(D z/(M z)^2))*φ z) = -(∫ z in K, (M z)⁻¹*smoothTestDerivative v φ z) at hh
  rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict] at hh
  exact hh

/-- Full local quotient rule. No lower bound on M is required, and the
numerator and denominator need only have their genuine weak derivatives.
All weighted integrabilities are explicit and use the limiting fields. -/
theorem local_weak_quotient
    (p P M D : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hp : HasWeakDirectionalDerivative p P v) (hM : HasWeakDirectionalDerivative M D v)
    (hnz : ∀ᵐ z ∂volume, M z ≠ 0)
    (hi : LocallyIntegrable (fun z => (M z)⁻¹) volume)
    (hDi : LocallyIntegrable (fun z => D z/(M z)^2) volume)
    (hpM : LocallyIntegrable (fun z => p z/M z) volume)
    (hPM : LocallyIntegrable (fun z => P z/M z) volume)
    (hpD : LocallyIntegrable (fun z => p z*D z/(M z)^2) volume) :
    HasWeakDirectionalDerivative (fun z => p z/M z)
      (fun z => P z/M z-p z*D z/(M z)^2) v := by
  have hinv := local_weak_inverse M D v hM hnz hi hDi
  have h1 : LocallyIntegrable (fun z => p z*(M z)⁻¹) volume := by simpa only [div_eq_mul_inv] using hpM
  have h2 : LocallyIntegrable (fun z => p z*(-(D z/(M z)^2))) volume := by
    convert hpD.neg using 1
    ext z; simp only [Pi.neg_apply,neg_div,mul_neg,div_eq_mul_inv,mul_assoc]
  have h3 : LocallyIntegrable (fun z => P z*(M z)⁻¹) volume := by simpa only [div_eq_mul_inv] using hPM
  have hh := local_weak_product p P (fun z => (M z)⁻¹) (fun z => -(D z/(M z)^2)) v hp hinv h1 h2 h3
  convert hh using 1
  · ext z; rw [div_eq_mul_inv]
  · ext z; simp only [div_eq_mul_inv]; ring

/-- Weighted value bound used by the DIRECT quotient proof. -/
theorem inverseRegularization_product_bound (ε s a : ℝ) (hε : 0 < ε) (hs : s ≠ 0) :
    |a*inverseRegularization ε s| ≤ |a/s| := by
  have hh := mul_le_mul_of_nonneg_left (inverseRegularization_weighted_bounds ε hε s hs).1 (abs_nonneg a)
  simpa only [abs_mul,abs_div,abs_inv,div_eq_mul_inv] using hh

/-- The majorant is the WEIGHTED numerator derivative, not D/M² alone. -/
theorem inverseRegularization_gradient_product_bound (ε s a d : ℝ) (hε : 0 < ε) (hs : s ≠ 0) :
    |a*(inverseRegularizationDeriv ε s*d)| ≤ |a*d/s^2| := by
  have hh := mul_le_mul_of_nonneg_right (inverseRegularization_weighted_bounds ε hε s hs).2 (abs_nonneg (a*d))
  have habs : |s^2| = s^2 := abs_of_nonneg (sq_nonneg _)
  simpa only [abs_mul,abs_div,habs,abs_inv,abs_of_nonneg (sq_nonneg s),div_eq_mul_inv,one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using hh

set_option maxHeartbeats 1800000 in
/-- DIRECT weak quotient. Unlike constructing an inverse weak derivative,
this requires neither 1/M nor DM/M² to be locally integrable. Only the
three actual quotient/flux terms p/M, P/M and pDM/M² are required. Thus no
unnecessary inverse moment or lower denominator bound is introduced.
All regularized product identities are DERIVED from the original weak
fields and then passed under those same three weighted majorants. -/
theorem local_weak_quotient_weighted
    (p P M D : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hp : HasWeakDirectionalDerivative p P v) (hM : HasWeakDirectionalDerivative M D v)
    (hnz : ∀ᵐ z ∂volume, M z ≠ 0)
    (hpM : LocallyIntegrable (fun z => p z/M z) volume)
    (hPM : LocallyIntegrable (fun z => P z/M z) volume)
    (hpD : LocallyIntegrable (fun z => p z*D z/(M z)^2) volume) :
    HasWeakDirectionalDerivative (fun z => p z/M z)
      (fun z => P z/M z-p z*D z/(M z)^2) v := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let b := fun n z => inverseRegularization (ε n) (M z)
  let B := fun n z => inverseRegularizationDeriv (ε n) (M z)*D z
  have hb (n : ℕ) : HasWeakDirectionalDerivative (b n) (B n) v :=
    local_weak_scalar_composition M D v hM (inverseRegularization (ε n))
      (inverseRegularizationDeriv (ε n)) (inverseRegularization_hasDerivAt (ε n) (hε n))
      (inverseRegularizationDeriv_continuous (ε n) (hε n)) (1/ε n) (by positivity)
      (inverseRegularizationDeriv_bound (ε n) (hε n))
  have hprod (n : ℕ) : LocallyIntegrable (fun z => p z*b n z) volume := by
    apply hpM.mono (hp.1.aestronglyMeasurable.mul (hb n).1.aestronglyMeasurable)
    exact hnz.mono (fun z hz => by simpa only [Pi.mul_apply,b,Real.norm_eq_abs] using inverseRegularization_product_bound (ε n) (M z) (p z) (hε n) hz)
  have hcross1 (n : ℕ) : LocallyIntegrable (fun z => p z*B n z) volume := by
    apply hpD.mono (hp.1.aestronglyMeasurable.mul (hb n).2.1.aestronglyMeasurable)
    exact hnz.mono (fun z hz => by simpa only [Pi.mul_apply,B,Real.norm_eq_abs] using inverseRegularization_gradient_product_bound (ε n) (M z) (p z) (D z) (hε n) hz)
  have hcross2 (n : ℕ) : LocallyIntegrable (fun z => P z*b n z) volume := by
    apply hPM.mono (hp.2.1.aestronglyMeasurable.mul (hb n).1.aestronglyMeasurable)
    exact hnz.mono (fun z hz => by simpa only [Pi.mul_apply,b,Real.norm_eq_abs] using inverseRegularization_product_bound (ε n) (M z) (P z) (hε n) hz)
  have hprodweak (n : ℕ) := local_weak_product p P (b n) (B n) v hp (hb n) (hprod n) (hcross1 n) (hcross2 n)
  refine ⟨hpM,hPM.sub hpD,?_⟩
  intro φ
  let K := tsupport (φ : (ℝ × ℝ) → ℝ)
  let κ := volume.restrict K
  have hMnz : ∀ᵐ z ∂κ, M z ≠ 0 := hnz.filter_mono ae_restrict_le
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hδc : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const).continuous
  obtain ⟨E,hE⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hδc
  have h1 := dominated_test_tendsto (μ := κ)
    (fun n z => P z*b n z+p z*B n z)
    (fun z => P z/M z-p z*D z/(M z)^2)
    (fun z => |P z/M z|+|p z*D z/(M z)^2|) φ
    (fun n => (hprodweak n).2.1.aestronglyMeasurable.restrict)
    ((hPM.integrableOn_isCompact φ.property.2).abs.add (hpD.integrableOn_isCompact φ.property.2).abs)
    (fun n => hMnz.mono (fun z hz => (abs_add_le _ _).trans
      (add_le_add (inverseRegularization_product_bound (ε n) (M z) (P z) (hε n) hz)
        (inverseRegularization_gradient_product_bound (ε n) (M z) (p z) (D z) (hε n) hz))))
    (hMnz.mono (fun z hz => by
      have ht := ((inverseRegularization_tendsto (M z) hz).const_mul (P z)).add
        (((inverseRegularizationDeriv_tendsto (M z) hz).mul_const (D z)).const_mul (p z))
      simpa [b,B,ε,div_eq_mul_inv,sub_eq_add_neg,mul_neg,neg_mul,mul_comm,mul_left_comm,mul_assoc] using ht))
    φ.property.1.continuous.aestronglyMeasurable |C| (abs_nonneg _)
    (ae_of_all _ (fun z => (hC z).trans (le_abs_self _)))
  have h2 := (dominated_test_tendsto (μ := κ) (fun n z => p z*b n z)
    (fun z => p z/M z) (fun z => |p z/M z|) (smoothTestDerivative v φ)
    (fun n => (hprod n).aestronglyMeasurable.restrict) (hpM.integrableOn_isCompact φ.property.2).abs
    (fun n => hMnz.mono (fun z hz => inverseRegularization_product_bound (ε n) (M z) (p z) (hε n) hz))
    (hMnz.mono (fun z hz => by simpa [b,ε,div_eq_mul_inv] using (inverseRegularization_tendsto (M z) hz).const_mul (p z)))
    hδc.aestronglyMeasurable |E| (abs_nonneg _) (ae_of_all _ (fun z => (hE z).trans (le_abs_self _)))).neg
  have he (n : ℕ) : (∫ z, (P z*b n z+p z*B n z)*φ z ∂κ) =
      -(∫ z, (p z*b n z)*smoothTestDerivative v φ z ∂κ) := by
    change (∫ z in K, (P z*b n z+p z*B n z)*φ z) = -(∫ z in K, (p z*b n z)*smoothTestDerivative v φ z)
    rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict]
    exact (hprodweak n).2.2 φ
  rw [show (fun n => ∫ z, (P z*b n z+p z*B n z)*φ z ∂κ) =
    (fun n => -(∫ z, (p z*b n z)*smoothTestDerivative v φ z ∂κ)) from funext he] at h1
  have hh := tendsto_nhds_unique h1 h2
  change (∫ z in K, (P z/M z-p z*D z/(M z)^2)*φ z) = -(∫ z in K, (p z/M z)*smoothTestDerivative v φ z) at hh
  rw [smooth_test_integral_restrict,smooth_test_derivative_integral_restrict] at hh
  exact hh
end
end LSV
