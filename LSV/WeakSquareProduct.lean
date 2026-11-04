import LSV.WeakScalarComposition

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

def squareCut (ε s : ℝ) : ℝ := s^2/(1+ε*s^2)
def squareCutDeriv (ε s : ℝ) : ℝ := 2*s/(1+ε*s^2)^2

theorem squareCut_hasDerivAt (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (squareCut ε) (squareCutDeriv ε s) s := by
  have hn : 1+ε*s^2 ≠ 0 := ne_of_gt (by positivity)
  convert ((hasDerivAt_id s).pow 2).div
    ((hasDerivAt_const s (1 : ℝ)).add (((hasDerivAt_id s).pow 2).const_mul ε)) hn using 1
  · ext x; simp [squareCut]
  · dsimp [squareCutDeriv]
    field_simp
    <;> ring

theorem squareCutDeriv_continuous (ε : ℝ) (hε : 0 < ε) : Continuous (squareCutDeriv ε) := by
  unfold squareCutDeriv
  exact (continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2)
    (fun s => ne_of_gt (sq_pos_of_pos (by positivity)))

theorem squareCutDeriv_bounds (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    |squareCutDeriv ε s| ≤ 2*|s| ∧ |squareCutDeriv ε s| ≤ 1+1/ε := by
  have hd : 1 ≤ 1+ε*s^2 := by linarith [mul_nonneg hε.le (sq_nonneg s)]
  have hd0 : 0 < 1+ε*s^2 := by linarith
  have hd2 : 1 ≤ (1+ε*s^2)^2 := one_le_pow₀ hd
  have ha : |squareCutDeriv ε s| = 2*|s|/(1+ε*s^2)^2 := by
    simp only [squareCutDeriv,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow,abs_of_pos hd0]
  rw [ha]
  constructor
  · exact div_le_self (by positivity) hd2
  · apply (div_le_iff₀ (sq_pos_of_pos hd0)).mpr
    have hc : 0 ≤ 1+1/ε := by positivity
    have hs : 2*|s| ≤ 1+s^2 := by nlinarith [sq_nonneg (|s|-1),sq_abs s]
    have hbase : 1+s^2 ≤ (1+1/ε)*(1+ε*s^2) := by
      have he : (1+1/ε)*(1+ε*s^2) = 1+s^2+ε*s^2+1/ε := by field_simp; ring
      rw [he]; linarith [mul_nonneg hε.le (sq_nonneg s),one_div_pos.mpr hε]
    exact hs.trans (hbase.trans (mul_le_mul_of_nonneg_left (by nlinarith : 1+ε*s^2 ≤ (1+ε*s^2)^2) hc))

theorem squareCut_bound (ε : ℝ) (hε : 0 < ε) (s : ℝ) : |squareCut ε s| ≤ s^2 := by
  have hd : 1 ≤ 1+ε*s^2 := by linarith [mul_nonneg hε.le (sq_nonneg s)]
  rw [squareCut,abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
  exact div_le_self (sq_nonneg _) hd

theorem squareCut_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => squareCut (1/((n:ℝ)+1)) s) atTop (𝓝 (s^2)) := by
  have hh := (tendsto_const_nhds (x := s^2) (f := atTop)).div
    (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (s^2)))
    (by norm_num : (1 : ℝ)+0*s^2 ≠ 0)
  change Tendsto (fun n : ℕ => s^2/(1+1/((n:ℝ)+1)*s^2)) atTop (𝓝 (s^2/(1+0*s^2))) at hh
  simpa [squareCut] using hh

theorem squareCutDeriv_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => squareCutDeriv (1/((n:ℝ)+1)) s) atTop (𝓝 (2*s)) := by
  have hh := (tendsto_const_nhds (x := 2*s) (f := atTop)).div
    ((tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (s^2))).pow 2)
    (by norm_num : ((1 : ℝ)+0*s^2)^2 ≠ 0)
  change Tendsto (fun n : ℕ => (2*s)/(1+1/((n:ℝ)+1)*s^2)^2) atTop (𝓝 ((2*s)/(1+0*s^2)^2)) at hh
  simpa [squareCutDeriv] using hh

set_option maxHeartbeats 1000000 in
/-- Weak square rule with only the integrability actually needed. It is
proved through bounded-derivative scalar cutoffs, not assumed as a weak rule.
In the book, p here can be sqrt(density), with p² and pD integrable by H1. -/
theorem weak_square_rule
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp2 : Integrable (fun z => (p z)^2) volume)
    (hpD : Integrable (fun z => p z*D z) volume) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z)) :
    ∀ φ : smoothCompactTests, (∫ z, (2*p z*D z)*φ z) =
      -(∫ z, (p z)^2*smoothTestDerivative v φ z) := by
  intro φ
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  obtain ⟨B,hB⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hφb (z : ℝ × ℝ) : |φ z| ≤ |B| := (hB z).trans (le_abs_self _)
  have hdc : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const).continuous
  obtain ⟨A,hA⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hdc
  have hdb (z : ℝ × ℝ) : |smoothTestDerivative v φ z| ≤ |A| := (hA z).trans (le_abs_self _)
  have ht1 := tendsto_integral_of_dominated_convergence (μ := volume)
    (fun z => (2*|B|)*|p z*D z|)
    (fun n => (((squareCutDeriv_continuous (ε n) (hε n)).comp_aestronglyMeasurable hp.aestronglyMeasurable).mul hD.aestronglyMeasurable).mul φ.property.1.continuous.aestronglyMeasurable)
    (hpD.abs.const_mul (2*|B|))
    (fun n => ae_of_all _ (fun z => by
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      have hh := mul_le_mul (squareCutDeriv_bounds (ε n) (hε n) (p z)).1 (hφb z)
        (abs_nonneg _) (by positivity : 0 ≤ 2*|p z|)
      have hh' := mul_le_mul_of_nonneg_right (squareCutDeriv_bounds (ε n) (hε n) (p z)).1 (abs_nonneg (D z))
      nlinarith [mul_le_mul_of_nonneg_right hh' (abs_nonneg (φ z)),mul_le_mul_of_nonneg_left (hφb z) (by positivity : 0 ≤ 2*|p z| *|D z|)]))
    (ae_of_all _ (fun z => by
      have hh := ((squareCutDeriv_tendsto (p z)).mul_const (D z)).mul_const (φ z)
      simpa only [Pi.mul_apply,ε,mul_assoc] using hh))
  have ht2 := (tendsto_integral_of_dominated_convergence (μ := volume)
    (fun z => |A| *(p z)^2)
    (fun n => ((show Continuous (squareCut (ε n)) from continuous_iff_continuousAt.mpr (fun s => (squareCut_hasDerivAt (ε n) (hε n) s).continuousAt)).comp_aestronglyMeasurable hp.aestronglyMeasurable).mul hdc.aestronglyMeasurable)
    (hp2.const_mul |A|)
    (fun n => ae_of_all _ (fun z => by
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      have hh := mul_le_mul (squareCut_bound (ε n) (hε n) (p z)) (hdb z)
        (abs_nonneg _) (sq_nonneg _)
      simpa only [mul_comm] using hh))
    (ae_of_all _ (fun z => (squareCut_tendsto (p z)).mul_const (smoothTestDerivative v φ z)))).neg
  have he (n : ℕ) := weak_scalar_composition p D hp hD v hweak
    (squareCut (ε n)) (squareCutDeriv (ε n)) (squareCut_hasDerivAt (ε n) (hε n))
    (squareCutDeriv_continuous (ε n) (hε n)) (1+1/ε n) (by positivity)
    (fun s => (squareCutDeriv_bounds (ε n) (hε n) s).2) φ
  have hef : (fun n => ∫ z, (squareCutDeriv (ε n) (p z)*D z)*φ z) =
      (fun n => -(∫ z, squareCut (ε n) (p z)*smoothTestDerivative v φ z)) := funext he
  simp only [Pi.mul_apply,mul_assoc] at ht1 ht2 hef
  rw [hef] at ht1
  simpa only [mul_assoc] using tendsto_nhds_unique ht1 ht2

set_option maxHeartbeats 1000000 in
/-- A genuine weak product rule obtained by polarization of the proved
square rule. Cross integrability is stated explicitly; it follows by
Cauchy--Schwarz for the H1 factors used in the book. No derivative formula
for the product is a premise. -/
theorem weak_product_rule
    (u U b B : (ℝ × ℝ) → ℝ)
    (hu : Integrable u volume) (hU : Integrable U volume)
    (hb : Integrable b volume) (hB : Integrable B volume)
    (hu2 : Integrable (fun z => (u z)^2) volume)
    (hb2 : Integrable (fun z => (b z)^2) volume)
    (huU : Integrable (fun z => u z*U z) volume)
    (hbB : Integrable (fun z => b z*B z) volume)
    (huB : Integrable (fun z => u z*B z) volume)
    (hbU : Integrable (fun z => b z*U z) volume)
    (hub : Integrable (fun z => u z*b z) volume) (v : ℝ × ℝ)
    (hwu : ∀ φ : smoothCompactTests, (∫ z, U z*φ z) = -(∫ z, u z*smoothTestDerivative v φ z))
    (hwb : ∀ φ : smoothCompactTests, (∫ z, B z*φ z) = -(∫ z, b z*smoothTestDerivative v φ z)) :
    ∀ φ : smoothCompactTests, (∫ z, (U z*b z+u z*B z)*φ z) =
      -(∫ z, (u z*b z)*smoothTestDerivative v φ z) := by
  have hs2 : Integrable (fun z => (u z+b z)^2) volume := by
    convert (hu2.add (hub.const_mul 2)).add hb2 using 1
    ext z; simp only [Pi.add_apply]; ring
  have hsD : Integrable (fun z => (u z+b z)*(U z+B z)) volume := by
    convert ((huU.add huB).add hbU).add hbB using 1
    ext z; simp only [Pi.add_apply]; ring
  have hws : ∀ φ : smoothCompactTests,
      (∫ z, (U z+B z)*φ z) = -(∫ z, (u z+b z)*smoothTestDerivative v φ z) := by
    intro φ
    have hi1 := smooth_test_derivative_integrable volume u hu v φ
    have hi2 := smooth_test_derivative_integrable volume b hb v φ
    have ht1 := smooth_test_value_integrable volume U hU φ
    have ht2 := smooth_test_value_integrable volume B hB φ
    simp_rw [add_mul]
    rw [integral_add ht1 ht2,integral_add hi1 hi2,hwu φ,hwb φ]
    ring
  intro φ
  have h1 := weak_square_rule u U hu hU hu2 huU v hwu φ
  have h2 := weak_square_rule b B hb hB hb2 hbB v hwb φ
  have h3 := weak_square_rule (fun z => u z+b z) (fun z => U z+B z)
    (hu.add hb) (hU.add hB) hs2 hsD v hws φ
  have hi (f : (ℝ × ℝ) → ℝ) (hf : Integrable f volume) : Integrable (fun z => f z*φ z) volume :=
    smooth_test_value_integrable volume f hf φ
  have hE : (∫ z, (2*(u z+b z)*(U z+B z))*φ z) =
      (∫ z, (2*u z*U z)*φ z)+(∫ z, (2*b z*B z)*φ z)+
      2*(∫ z, (U z*b z+u z*B z)*φ z) := by
    have hbU' : Integrable (fun z => U z*b z) volume := by simpa only [mul_comm] using hbU
    have he : (fun z => (2*(u z+b z)*(U z+B z))*φ z) =
        (fun z => (2*u z*U z)*φ z+(2*b z*B z)*φ z+2*((U z*b z+u z*B z)*φ z)) := by ext z; ring
    have hiU : Integrable (fun z => (2*u z*U z)*φ z) volume := by
      simpa only [mul_assoc] using (hi _ huU).const_mul 2
    have hiB : Integrable (fun z => (2*b z*B z)*φ z) volume := by
      simpa only [mul_assoc] using (hi _ hbB).const_mul 2
    have hiC := (hi _ (hbU'.add huB)).const_mul 2
    change Integrable (fun z => 2*((U z*b z+u z*B z)*φ z)) volume at hiC
    have hiSum : Integrable (fun z => (2*u z*U z)*φ z+(2*b z*B z)*φ z) volume := hiU.add hiB
    rw [he,integral_add hiSum hiC,integral_add hiU hiB,integral_const_mul]
  have hV : (∫ z, (u z+b z)^2*smoothTestDerivative v φ z) =
      (∫ z, (u z)^2*smoothTestDerivative v φ z)+
      (∫ z, (b z)^2*smoothTestDerivative v φ z)+
      2*(∫ z, (u z*b z)*smoothTestDerivative v φ z) := by
    have he : (fun z => (u z+b z)^2*smoothTestDerivative v φ z) =
        (fun z => (u z)^2*smoothTestDerivative v φ z+(b z)^2*smoothTestDerivative v φ z+
          2*((u z*b z)*smoothTestDerivative v φ z)) := by ext z; ring
    rw [he,integral_add,integral_add,integral_const_mul]
    all_goals try { exact (smooth_test_derivative_integrable volume _ hu2 v φ).add (smooth_test_derivative_integrable volume _ hb2 v φ) }
    all_goals try { exact smooth_test_derivative_integrable volume _ hu2 v φ }
    all_goals try { exact smooth_test_derivative_integrable volume _ hb2 v φ }
    all_goals try { exact (smooth_test_derivative_integrable volume _ hub v φ).const_mul 2 }
  rw [hE,hV] at h3
  linarith
end
end LSV
