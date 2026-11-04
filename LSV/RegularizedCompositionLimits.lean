import LSV.RootWeakLimit
import LSV.NonlinearSources

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The regularized multiplier is bounded on the whole nonnegative half-line. -/
theorem integrable_regularized_gradient (p D : Ω → ℝ) (α ε : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hp : AEStronglyMeasurable p μ) (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x) (hD : Integrable D μ) :
    Integrable (fun x => regularizedRootGradient α ε (p x) (D x)) μ := by
  have hm : AEStronglyMeasurable (fun x => regularizedRootGradient α ε (p x) (D x)) μ :=
    (((hp.aemeasurable.add_const ε).pow_const (α-1)).aestronglyMeasurable.const_mul α).mul hD.aestronglyMeasurable
  apply (hD.abs.const_mul (α*ε^(α-1))).mono' hm
  filter_upwards [hp0] with x hx
  have hh := Real.rpow_le_rpow_of_nonpos hε (by linarith : ε ≤ p x+ε) (by linarith : α-1 ≤ 0)
  simp only [regularizedRootGradient, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα.le,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ p x+ε) (α-1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hα.le) (abs_nonneg _)

/-- Strong coefficient convergence for the bounded regularized derivative.
No convergence of unregularized scores, nor a common density dominator, is used. -/
theorem regularized_gradient_stability_L1
    (pn Dn : ℕ → Ω → ℝ) (p D : Ω → ℝ) (α ε : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hpn : ∀ n, AEStronglyMeasurable (pn n) μ) (hp : AEStronglyMeasurable p μ)
    (hDn : ∀ n, Integrable (Dn n) μ) (hD : Integrable D μ)
    (hpn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x) (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hDt : Tendsto (fun n => ∫ x, |Dn n x-D x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => regularizedRootGradient α ε (p x) (D x)) μ ∧
    Tendsto (fun n => ∫ x, |regularizedRootGradient α ε (pn n x) (Dn n x)-
      regularizedRootGradient α ε (p x) (D x)| ∂μ) atTop (𝓝 0) := by
  let an := fun n x => α*(pn n x+ε)^(α-1)
  let a := fun x => α*(p x+ε)^(α-1)
  have hm (n : ℕ) : AEStronglyMeasurable (an n) μ :=
    (((hpn n).aemeasurable.add_const ε).pow_const (α-1)).aestronglyMeasurable.const_mul α
  have hma : AEStronglyMeasurable a μ :=
    ((hp.aemeasurable.add_const ε).pow_const (α-1)).aestronglyMeasurable.const_mul α
  have hb (n : ℕ) : ∀ᵐ x ∂μ, |an n x| ≤ α*ε^(α-1) := by
    filter_upwards [hpn0 n] with x hx
    have hh := Real.rpow_le_rpow_of_nonpos hε (by linarith : ε ≤ pn n x+ε) (by linarith : α-1 ≤ 0)
    dsimp [an]
    rw [abs_mul, abs_of_nonneg hα.le, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ pn n x+ε) (α-1))]
    exact mul_le_mul_of_nonneg_left hh hα.le
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x)) := by
    filter_upwards [hpt,hp0] with x hx hpz
    exact ((hx.add_const ε).rpow_const (p := α-1) (Or.inl (ne_of_gt (by linarith : 0 < p x+ε)))).const_mul α
  exact bounded_multiplier_L1 Dn an D a (α*ε^(α-1)) hDn hD hm hma
    (mul_nonneg hα.le (Real.rpow_nonneg hε.le _)) hb ht hDt

/-- Local strong convergence of the compositions from L¹ and a.e. density
convergence. The +1 majorant is local only; no extra moment of p is imposed. -/
theorem regularized_root_stability_L1 [IsFiniteMeasure μ]
    (pn : ℕ → Ω → ℝ) (p : Ω → ℝ) (α ε : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hpn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x) (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hL1 : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |regularizedRoot α ε (pn n x)-regularizedRoot α ε (p x)| ∂μ)
      atTop (𝓝 0) := by
  let Pn := fun n x => pn n x+1
  let P := fun x => p x+1
  let an := fun n x => regularizedRoot α ε (pn n x)/(pn n x+1)
  let a := fun x => regularizedRoot α ε (p x)/(p x+1)
  have hPi (n : ℕ) : Integrable (Pn n) μ := (hpn n).add (integrable_const 1)
  have hP : Integrable P μ := hp.add (integrable_const 1)
  have hm (n : ℕ) : AEStronglyMeasurable (an n) μ := ae_real_div
    (integrable_regularized_root (pn n) α ε (hpn n) (hpn0 n) hα.le hα1 hε hε1).aestronglyMeasurable
    (hPi n).aestronglyMeasurable
  have hma : AEStronglyMeasurable a μ := ae_real_div
    (integrable_regularized_root p α ε hp hp0 hα.le hα1 hε hε1).aestronglyMeasurable hP.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂μ, |an n x| ≤ 3 := by
    filter_upwards [hpn0 n] with x hx
    dsimp [an]
    rw [abs_div, abs_of_pos (by linarith : 0 < pn n x+1)]
    apply (div_le_iff₀ (by linarith : 0 < pn n x+1)).mpr
    have hh := regularizedRoot_abs_bound α ε (pn n x) hx hε hε1 hα.le hα1
    linarith
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x)) := by
    filter_upwards [hpt,hp0] with x hx hpz
    have hn := ((hx.add_const ε).rpow_const (p := α) (Or.inr hα.le)).sub_const (ε^α)
    exact hn.div (hx.add_const 1) (ne_of_gt (by linarith : 0 < p x+1))
  have hPL1 : Tendsto (fun n => ∫ x, |Pn n x-P x| ∂μ) atTop (𝓝 0) := by
    simpa only [Pn,P, add_sub_add_right_eq_sub] using hL1
  have hconv := (bounded_multiplier_L1 Pn an P a 3 hPi hP hm hma (by norm_num) hb ht hPL1).2
  apply hconv.congr'
  exact Eventually.of_forall (fun n => by
    apply integral_congr_ae
    filter_upwards [hpn0 n,hp0] with x hx hy
    dsimp [an,a,Pn,P]
    rw [div_mul_cancel₀ _ (ne_of_gt (by linarith : 0 < pn n x+1)),
      div_mul_cancel₀ _ (ne_of_gt (by linarith : 0 < p x+1))])

/-- Restricting to the support of a test preserves strong L¹ convergence. -/
theorem L1_tendsto_restrict (fn : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (ht : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0)) (s : Set Ω) :
    Tendsto (fun n => ∫ x in s, |fn n x-f x| ∂μ) atTop (𝓝 0) := by
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _))
    (fun n => integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun x => abs_nonneg _))
      ((hfn n).sub hf).abs) ht
end
end LSV
