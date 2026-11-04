import LSV.WeakEntropyLimit
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace LSV
noncomputable section

/-- The entropy integrand is subquadratic, including at zero. -/
theorem mulLog_subquadratic (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → |x*Real.log x| ≤ ε*x^2+K := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound hε)
  let S := max R 1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.abs.continuousOn : ContinuousOn (fun x : ℝ => |x*Real.log x|) (Icc 0 S))
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx
  by_cases hxs : x ≤ S
  · have hh := hB x ⟨hx,hxs⟩
    rw [Real.norm_eq_abs,abs_abs] at hh
    nlinarith [sq_nonneg x,le_max_left B 0]
  · have hsx : S ≤ x := le_of_lt (lt_of_not_ge hxs)
    have hrx : R ≤ x := (le_max_left R 1).trans hsx
    have hh := hR x hrx
    simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg hx] at hh
    rw [abs_mul,abs_of_nonneg hx]
    have hm := mul_le_mul_of_nonneg_left hh hx
    nlinarith [le_max_right B 0]

/-- The same growth control works for every m>1, including the book's
whole-space local exponent m=7/4; no replacement by a uniform L² bound is made. -/
theorem mulLog_subpower (m ε : ℝ) (hm : 1 < m) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → |x*Real.log x| ≤ ε*x^m+K := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((isLittleO_log_rpow_atTop (by linarith : 0 < m-1)).bound hε)
  let S := max R 1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.abs.continuousOn : ContinuousOn (fun x : ℝ => |x*Real.log x|) (Icc 0 S))
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx
  by_cases hxs : x ≤ S
  · have hh := hB x ⟨hx,hxs⟩
    rw [Real.norm_eq_abs,abs_abs] at hh
    nlinarith [Real.rpow_nonneg hx m,le_max_left B 0]
  · have hsx : S < x := lt_of_not_ge hxs
    have hxp : 0 < x := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right R 1) hsx)
    have hh := hR x (le_trans (le_max_left R 1) (le_of_lt hsx))
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx (m-1))] at hh
    have hr : x^(m-1)*x = x^m := by
      rw [← Real.rpow_add_one (ne_of_gt hxp)]
      congr 1; ring
    have hi := mul_le_mul_of_nonneg_right hh hx
    rw [mul_assoc,hr] at hi
    rw [abs_mul,abs_of_nonneg hx]
    nlinarith [le_max_right B 0]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Bounded L² moments imply uniform integrability for every subquadratic
continuous integrand. No pointwise bound on the sequence or common dominator
is added. This is the uniform-integrability step needed before Vitali. -/
theorem growth_uniformIntegrable
    (f : ℕ → Ω → ℝ) (W Φ : ℝ → ℝ) (C : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => W (f n x)) μ)
    (hWpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ W (f n x))
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, W (f n x) ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hΦ : Continuous Φ)
    (hgrowth : ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |Φ x| ≤ ε*W x+K) :
    UniformIntegrable (fun n x => Φ (f n x)) 1 μ := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => Φ (f n x)) μ := hΦ.comp_aestronglyMeasurable (hf n)
  obtain ⟨K₁,hK₁,hg₁⟩ := hgrowth 1 one_pos
  have hint (n : ℕ) : Integrable (fun x => Φ (f n x)) μ := by
    apply (((hsq n).const_mul 1).add (integrable_const K₁)).mono' (hm n)
    filter_upwards [hpos n] with x hx
    simpa only [Pi.add_apply,Real.norm_eq_abs] using hg₁ (f n x) hx
  have hu : UnifIntegrable (fun n x => Φ (f n x)) 1 μ := by
    apply unifIntegrable_iff'.mpr
    intro ε hε
    by_cases htop : ε = ∞
    · subst ε
      exact ⟨1,zero_lt_one,fun _ _ _ _ => le_top⟩
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    let η := ε.toReal/(2*(C+1))
    have hη : 0 < η := div_pos he (by positivity)
    obtain ⟨K,hK,hg⟩ := hgrowth η hη
    let δ := ε.toReal/(2*(K+1))
    have hδ : 0 < δ := div_pos he (by positivity)
    refine ⟨ENNReal.ofReal δ,ENNReal.ofReal_pos.mpr hδ,?_⟩
    intro n s hs hμs
    have him : Integrable (fun x => Φ (f n x)) (μ.restrict s) := (hint n).restrict
    have hμreal : (μ s).toReal ≤ δ := by
      have hh := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hμs
      simpa only [ENNReal.toReal_ofReal (le_of_lt hδ)] using hh
    have hi : (∫ x in s, |Φ (f n x)| ∂μ) ≤ η*C+K*δ := by
      have hpoint : (fun x => |Φ (f n x)|) ≤ᵐ[μ.restrict s] (fun x => η*W (f n x)+K) := by
        filter_upwards [(hpos n).filter_mono ae_restrict_le] with x hx
        exact hg (f n x) hx
      have hh := integral_mono_ae him.abs
        (((hsq n).restrict.const_mul η).add (integrable_const K)) hpoint
      change (∫ x in s, |Φ (f n x)| ∂μ) ≤ (∫ x in s, η*W (f n x)+K ∂μ) at hh
      have hterm : Integrable (fun x => η*W (f n x)) (μ.restrict s) := (hsq n).restrict.const_mul η
      rw [integral_add hterm (integrable_const K),integral_const_mul,integral_const] at hh
      simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] at hh
      have hsqbound : (∫ x in s, W (f n x) ∂μ) ≤ C :=
        (setIntegral_le_integral (hsq n) (hWpos n)).trans (hbound n)
      nlinarith [mul_le_mul_of_nonneg_left hsqbound (le_of_lt hη),mul_le_mul_of_nonneg_left hμreal hK]
    have hcost : η*C+K*δ ≤ ε.toReal := by
      dsimp [η,δ]
      have h₁ : ε.toReal/(2*(C+1))*C ≤ ε.toReal/2 := by
        calc
          _ = (ε.toReal*C)/(2*(C+1)) := by ring
          _ ≤ ε.toReal/2 := (div_le_iff₀ (by positivity : 0 < 2*(C+1))).mpr (by nlinarith)
      have h₂ : K*(ε.toReal/(2*(K+1))) ≤ ε.toReal/2 := by
        calc
          _ = (K*ε.toReal)/(2*(K+1)) := by ring
          _ ≤ ε.toReal/2 := (div_le_iff₀ (by positivity : 0 < 2*(K+1))).mpr (by nlinarith)
      linarith
    rw [eLpNorm_one_eq_lintegral_enorm him.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm him]
    simp only [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (hi.trans hcost)).trans_eq (ENNReal.ofReal_toReal htop)
  refine ⟨hu,?_⟩
  let B := C+K₁*(μ Set.univ).toReal
  have hb (n : ℕ) : eLpNorm (fun x => Φ (f n x)) 1 μ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_one_eq_lintegral_enorm (hm n),← ofReal_integral_norm_eq_lintegral_enorm (hint n)]
    apply ENNReal.ofReal_le_ofReal
    have hi := integral_mono_ae (hint n).norm
      ((hsq n).add (integrable_const K₁)) (by
        filter_upwards [hpos n] with x hx
        simpa only [Pi.add_apply,Real.norm_eq_abs,one_mul] using hg₁ (f n x) hx)
    change (∫ x, ‖Φ (f n x)‖ ∂μ) ≤ (∫ x, W (f n x)+K₁ ∂μ) at hi
    rw [integral_add (hsq n) (integrable_const K₁),integral_const] at hi
    simp only [measureReal_def,smul_eq_mul,Real.norm_eq_abs] at hi
    dsimp [B]
    linarith [hbound n]
  exact ⟨Real.toNNReal B,fun n => hb n⟩

theorem subquadratic_uniformIntegrable
    (f : ℕ → Ω → ℝ) (Φ : ℝ → ℝ) (C : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => (f n x)^2) μ)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, (f n x)^2 ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hΦ : Continuous Φ)
    (hgrowth : ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |Φ x| ≤ ε*x^2+K) :
    UniformIntegrable (fun n x => Φ (f n x)) 1 μ := by
  exact growth_uniformIntegrable f (fun x => x^2) Φ C hf hsq
    (fun n => Eventually.of_forall (fun x => sq_nonneg _)) hC hbound hpos hΦ hgrowth

/-- Vitali: entropy converges in L¹ from the book's a.e. subsequence and
uniform L² bound. Uniform integrability is a CONCLUSION, not a premise. -/
theorem entropy_vitali_L1 (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => (f n x)^2) μ)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, (f n x)^2 ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable (fun x => g x*Real.log (g x)) μ ∧
    Tendsto (fun n => ∫ x, |f n x*Real.log (f n x)-g x*Real.log (g x)| ∂μ) atTop (𝓝 0) := by
  have hui := subquadratic_uniformIntegrable f (fun x => x*Real.log x) C hf hsq hC hbound hpos
    Real.continuous_mul_log mulLog_subquadratic
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x*Real.log (f n x)) atTop (𝓝 (g x*Real.log (g x))) :=
    hconv.mono (fun x hx => Real.continuous_mul_log.continuousAt.tendsto.comp hx)
  have hg := hui.integrable_of_ae_tendsto ht
  refine ⟨hg,?_⟩
  have hv := tendsto_Lp_finite_of_tendsto_ae (μ := μ) (p := 1) le_rfl (by norm_num)
    (fun n => hui.aestronglyMeasurable n) (memLp_one_iff_integrable.mpr hg) hui.1 ht
  have he (n : ℕ) : (∫ x, |f n x*Real.log (f n x)-g x*Real.log (g x)| ∂μ) =
      (eLpNorm (fun x => f n x*Real.log (f n x)-g x*Real.log (g x)) 1 μ).toReal := by
    have hi : Integrable (fun x => f n x*Real.log (f n x)-g x*Real.log (g x)) μ :=
      (memLp_one_iff_integrable.mp (hui.memLp n)).sub hg
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg _))]
    rfl
  simp_rw [he]
  exact ENNReal.tendsto_toReal (by simp) |>.comp hv

/-- Vitali with exactly any available density moment m>1. -/
theorem entropy_vitali_Lp (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (m C : ℝ) (hm : 1 < m)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hsq : ∀ n, Integrable (fun x => (f n x)^m) μ)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, (f n x)^m ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable (fun x => g x*Real.log (g x)) μ ∧
    Tendsto (fun n => ∫ x, |f n x*Real.log (f n x)-g x*Real.log (g x)| ∂μ) atTop (𝓝 0) := by
  have hui := growth_uniformIntegrable f (fun x => x^m) (fun x => x*Real.log x) C hf hsq
    (fun n => (hpos n).mono (fun x hx => Real.rpow_nonneg hx m)) hC hbound hpos
    Real.continuous_mul_log (mulLog_subpower m · hm)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x*Real.log (f n x)) atTop (𝓝 (g x*Real.log (g x))) :=
    hconv.mono (fun x hx => Real.continuous_mul_log.continuousAt.tendsto.comp hx)
  have hg := hui.integrable_of_ae_tendsto ht
  refine ⟨hg,?_⟩
  have hv := tendsto_Lp_finite_of_tendsto_ae (μ := μ) (p := 1) le_rfl (by norm_num)
    (fun n => hui.aestronglyMeasurable n) (memLp_one_iff_integrable.mpr hg) hui.1 ht
  have he (n : ℕ) : (∫ x, |f n x*Real.log (f n x)-g x*Real.log (g x)| ∂μ) =
      (eLpNorm (fun x => f n x*Real.log (f n x)-g x*Real.log (g x)) 1 μ).toReal := by
    have hi : Integrable (fun x => f n x*Real.log (f n x)-g x*Real.log (g x)) μ :=
      (memLp_one_iff_integrable.mp (hui.memLp n)).sub hg
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg _))]
    rfl
  simp_rw [he]
  exact ENNReal.tendsto_toReal (by simp) |>.comp hv

end
end LSV
