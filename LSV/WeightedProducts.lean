import LSV.NonlinearSources
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fatou in real-integral notation; the limit moment and its integrability
are conclusions. Valid on an infinite measure space. -/
theorem nonnegative_fatou_bound (fn : ℕ → Ω → ℝ) (f : Ω → ℝ) (C : ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : AEStronglyMeasurable f μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ fn n x) (hp : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hb : ∀ n, (∫ x, fn n x ∂μ) ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have he (n : ℕ) : eLpNorm (fn n) 1 μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_one_eq_lintegral_enorm (hfn n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hfn n)]
    apply ENNReal.ofReal_le_ofReal
    have hh : (∫ x, ‖fn n x‖ ∂μ) = ∫ x, fn n x ∂μ := by
      apply integral_congr_ae
      exact (hn n).mono (fun x hx => Real.norm_of_nonneg hx)
    rw [hh]; exact hb n
  have hl := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall he)
    (fun n => (hfn n).aestronglyMeasurable) hf ht
  have hi : Integrable f μ := memLp_one_iff_integrable.mp
    (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)
  refine ⟨hi,?_⟩
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  rw [eLpNorm_one_eq_lintegral_enorm hf,← ofReal_integral_norm_eq_lintegral_enorm hi] at hl
  have hh : (∫ x, ‖f x‖ ∂μ) = ∫ x, f x ∂μ :=
    integral_congr_ae (hp.mono (fun x hx => Real.norm_of_nonneg hx))
  rw [hh] at hl
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hl

def clip (R z : ℝ) : ℝ := max (-R) (min z R)

theorem continuous_clip (R : ℝ) : Continuous (clip R) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clip_abs_le (R z : ℝ) (hR : 0 ≤ R) : |clip R z| ≤ R := by
  dsimp [clip]
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clip_eq (R z : ℝ) (hz : |z| ≤ R) : clip R z = z := by
  rw [abs_le] at hz
  simp only [clip,min_eq_left hz.2,max_eq_right hz.1]

theorem clip_error_le_abs (R z : ℝ) (hR : 0 ≤ R) : |z-clip R z| ≤ |z| := by
  by_cases h₁ : z < -R
  · have he : clip R z = -R := by dsimp [clip]; rw [min_eq_left (by linarith),max_eq_left (le_of_lt h₁)]
    rw [he,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith
  · by_cases h₂ : R < z
    · have he : clip R z = R := by dsimp [clip]; rw [min_eq_right (le_of_lt h₂),max_eq_right (by linarith)]
      rw [he,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      linarith
    · rw [clip_eq R z (abs_le.mpr ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩),sub_self,abs_zero]
      exact abs_nonneg _

/-- Exact tail rate R^(1-s), for every exponent s>1 from the book. -/
theorem clip_moment_tail (R z s : ℝ) (hR : 0 < R) (hs : 1 < s) :
    |z-clip R z| ≤ R^(1-s)*|z|^s := by
  by_cases hz : |z| ≤ R
  · rw [clip_eq R z hz,sub_self,abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hR) _) (Real.rpow_nonneg (abs_nonneg z) _)
  · have hrz : R ≤ |z| := le_of_lt (lt_of_not_ge hz)
    have hzp : 0 < |z| := lt_of_lt_of_le hR hrz
    have hh := Real.rpow_le_rpow (le_of_lt hR) hrz (by linarith : 0 ≤ s-1)
    have hm := mul_le_mul_of_nonneg_right hh (abs_nonneg z)
    have hez : |z|^(s-1)*|z| = |z|^s := by
      rw [← Real.rpow_add_one (ne_of_gt hzp)]; congr 1; ring
    rw [hez] at hm
    have hc := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (le_of_lt hR) (1-s))
    have heR : R^(1-s)*R^(s-1) = 1 := by
      rw [← Real.rpow_add hR]; norm_num
    have he : R^(1-s)*(R^(s-1)*|z|) = |z| := by rw [← mul_assoc,heR,one_mul]
    rw [he] at hc
    exact (clip_error_le_abs R z (le_of_lt hR)).trans hc

theorem abs_le_one_add_rpow (z s : ℝ) (hs : 1 < s) : |z| ≤ 1+|z|^s := by
  by_cases hz : |z| ≤ 1
  · nlinarith [Real.rpow_nonneg (abs_nonneg z) s]
  · have hh := Real.self_le_rpow_of_one_le (le_of_lt (lt_of_not_ge hz)) (le_of_lt hs)
    linarith

/-- Integrability of hp follows from density integrability and the s-moment. -/
theorem integrable_weighted_of_moment (p h : Ω → ℝ) (s : ℝ) (hs : 1 < s)
    (hp : Integrable p μ) (hh : AEStronglyMeasurable h μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hm : Integrable (fun x => |h x|^s*p x) μ) : Integrable (fun x => h x*p x) μ := by
  apply (hp.add hm).mono' (hh.mul hp.aestronglyMeasurable)
  filter_upwards [hpp] with x hx
  simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg hx,Pi.add_apply]
  have ht := mul_le_mul_of_nonneg_right (abs_le_one_add_rpow (h x) s hs) hx
  nlinarith

/-- Quantitative weighted truncation estimate, with the same s>1 as the book. -/
theorem weighted_clip_tail (p h : Ω → ℝ) (R s C : ℝ) (hR : 0 < R) (hs : 1 < s)
    (hp : Integrable p μ) (hh : AEStronglyMeasurable h μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hm : Integrable (fun x => |h x|^s*p x) μ)
    (hbound : (∫ x, |h x|^s*p x ∂μ) ≤ C) :
    (∫ x, |h x*p x-clip R (h x)*p x| ∂μ) ≤ R^(1-s)*C := by
  have hic := hp.bdd_mul ((continuous_clip R).comp_aestronglyMeasurable hh)
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using clip_abs_le R (h x) (le_of_lt hR)))
  have hi := integrable_weighted_of_moment p h s hs hp hh hpp hm
  have hm' : Integrable (fun x => R^(1-s)*(|h x|^s*p x)) μ := hm.const_mul _
  have hh' := integral_mono_ae (hi.sub hic).abs hm' (by
    filter_upwards [hpp] with x hx
    simp only [Pi.sub_apply]
    have he : h x*p x-clip R (h x)*p x = (h x-clip R (h x))*p x := by ring
    rw [he,abs_mul,abs_of_nonneg hx]
    have ht := mul_le_mul_of_nonneg_right (clip_moment_tail R (h x) s hR hs) hx
    simpa only [mul_assoc] using ht)
  rw [integral_const_mul] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (le_of_lt hR) _))

/-- Complete weighted-products lemma of the book, on ANY measure space.
No finite measure, bounded weight, uniform L² moment, or common dominator is
assumed. The limiting moment is derived by Fatou. -/
theorem weighted_products_L1 (pn hn : ℕ → Ω → ℝ) (p h : Ω → ℝ) (s C : ℝ)
    (hs : 1 < s) (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hhn : ∀ n, AEStronglyMeasurable (hn n) μ) (hh : AEStronglyMeasurable h μ)
    (hpp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hpae : ∀ᵐ x ∂μ, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hhae : ∀ᵐ x ∂μ, Tendsto (fun n => hn n x) atTop (𝓝 (h x)))
    (hpm : ∀ n, Integrable (fun x => |hn n x|^s*pn n x) μ)
    (hbound : ∀ n, (∫ x, |hn n x|^s*pn n x ∂μ) ≤ C)
    (hpt : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => h x*p x) μ ∧
    Tendsto (fun n => ∫ x, |hn n x*pn n x-h x*p x| ∂μ) atTop (𝓝 0) := by
  have hpp' : ∀ᵐ x ∂μ, 0 ≤ p x := by
    filter_upwards [ae_all_iff.mpr hpp,hpae] with x hx ht
    exact ge_of_tendsto ht (Eventually.of_forall hx)
  have hmt : ∀ᵐ x ∂μ, Tendsto (fun n => |hn n x|^s*pn n x) atTop (𝓝 (|h x|^s*p x)) := by
    filter_upwards [hhae,hpae] with x hx hy
    exact (hx.abs.rpow_const (Or.inr (by linarith : 0 ≤ s))).mul hy
  have hmmeas : AEStronglyMeasurable (fun x => |h x|^s*p x) μ :=
    ((continuous_abs.rpow_const (fun x => Or.inr (by linarith : 0 ≤ s))).comp_aestronglyMeasurable hh).mul hp.aestronglyMeasurable
  have hlim := nonnegative_fatou_bound (fun n x => |hn n x|^s*pn n x)
    (fun x => |h x|^s*p x) C hpm hmmeas
    (fun n => (hpp n).mono (fun x hx => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx))
    (hpp'.mono (fun x hx => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx)) hbound hmt
  have hi := integrable_weighted_of_moment p h s hs hp hh hpp' hlim.1
  have hin (n : ℕ) := integrable_weighted_of_moment (pn n) (hn n) s hs (hpn n) (hhn n) (hpp n) (hpm n)
  refine ⟨hi,?_⟩
  have hC : 0 ≤ C := (integral_nonneg_of_ae ((hpp 0).mono
    (fun x hx => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx))).trans (hbound 0)
  have htrunc (R : ℝ) (hR : 0 < R) := bounded_multiplier_L1 pn
    (fun n x => clip R (hn n x)) p (fun x => clip R (h x)) R hpn hp
    (fun n => (continuous_clip R).comp_aestronglyMeasurable (hhn n))
    ((continuous_clip R).comp_aestronglyMeasurable hh) (le_of_lt hR)
    (fun n => Eventually.of_forall (fun x => clip_abs_le R (hn n x) (le_of_lt hR)))
    (hhae.mono (fun x hx => (continuous_clip R).continuousAt.tendsto.comp hx)) hpt
  have hrate : Tendsto (fun R : ℝ => 2*C*R^(1-s)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < s-1)).const_mul (2*C)
    simpa only [neg_sub,mul_zero] using ht
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨R,hRpos,hRrate⟩ : ∃ R : ℝ, 0 < R ∧ 2*C*R^(1-s) < ε/2 := by
    have ht := hrate.eventually (gt_mem_nhds (by linarith : 0 < ε/2))
    obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.and (eventually_gt_atTop 0))
    exact ⟨R,(hR R le_rfl).2,(hR R le_rfl).1⟩
  have hc := (htrunc R hRpos).2
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hc (ε/2) (by linarith)
  refine ⟨N,?_⟩
  intro n hnN
  have htailn := weighted_clip_tail (pn n) (hn n) R s C hRpos hs (hpn n) (hhn n) (hpp n) (hpm n) (hbound n)
  have htail := weighted_clip_tail p h R s C hRpos hs hp hh hpp' hlim.1 hlim.2
  have hicn := (hpn n).bdd_mul ((continuous_clip R).comp_aestronglyMeasurable (hhn n))
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using clip_abs_le R (hn n x) (le_of_lt hRpos)))
  have hic := (htrunc R hRpos).1
  have ht₁ : Integrable (fun x => |hn n x*pn n x-clip R (hn n x)*pn n x|) μ := ((hin n).sub hicn).abs
  have ht₂ : Integrable (fun x => |clip R (hn n x)*pn n x-clip R (h x)*p x|) μ := (hicn.sub hic).abs
  have ht₃ : Integrable (fun x => |h x*p x-clip R (h x)*p x|) μ := (hi.sub hic).abs
  have hb : (∫ x, |hn n x*pn n x-h x*p x| ∂μ) ≤
      (∫ x, |hn n x*pn n x-clip R (hn n x)*pn n x| ∂μ)+
      (∫ x, |clip R (hn n x)*pn n x-clip R (h x)*p x| ∂μ)+
      (∫ x, |h x*p x-clip R (h x)*p x| ∂μ) := by
    have hsum : Integrable (fun x => |hn n x*pn n x-clip R (hn n x)*pn n x|+
        |clip R (hn n x)*pn n x-clip R (h x)*p x|) μ := ht₁.add ht₂
    rw [← integral_add ht₁ ht₂,← integral_add hsum ht₃]
    apply integral_mono ((hin n).sub hi).abs (hsum.add ht₃)
    intro x
    simp only [Pi.sub_apply,Pi.add_apply]
    have h₁ := abs_sub_le (hn n x*pn n x) (clip R (hn n x)*pn n x) (h x*p x)
    have h₂ := abs_sub_le (clip R (hn n x)*pn n x) (clip R (h x)*p x) (h x*p x)
    rw [abs_sub_comm (clip R (h x)*p x) (h x*p x)] at h₂
    linarith
  have hsmall := hN n hnN
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))] at hsmall ⊢
  nlinarith

end
end LSV
