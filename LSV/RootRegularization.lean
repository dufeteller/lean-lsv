import LSV.SmoothWeakDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section

/-- The book's regularization, with a generic exponent 0<α<1. -/
def regularizedRoot (α ε z : ℝ) : ℝ := (z+ε)^α-ε^α

def regularizedRootGradient (α ε p D : ℝ) : ℝ := α*(p+ε)^(α-1)*D

def rootGradient (α p D : ℝ) : ℝ := α*p^(α-1)*D

theorem rpow_le_one_add (z α : ℝ) (hz : 0 ≤ z) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    z^α ≤ 1+z := by
  by_cases hz1 : z ≤ 1
  · linarith [Real.rpow_le_one hz hz1 hα]
  · linarith [Real.rpow_le_self_of_one_le (le_of_lt (lt_of_not_ge hz1)) hα1]

/-- This is an ordinary scalar derivative, not yet a weak chain rule. -/
theorem regularizedRoot_hasDerivAt (α ε z : ℝ) (hz : 0 ≤ z) (hε : 0 < ε) :
    HasDerivAt (regularizedRoot α ε) (α*(z+ε)^(α-1)) z := by
  have h := (Real.hasDerivAt_rpow_const (p := α)
    (Or.inl (ne_of_gt (by linarith : 0 < z+ε)))).comp z ((hasDerivAt_id z).add_const ε)
  convert! h.sub_const (ε^α) using 1 <;> simp [regularizedRoot, Function.comp_def]

theorem regularizedRoot_tendsto (α z : ℝ) (hα : 0 < α) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => regularizedRoot α (ε n) z) atTop (𝓝 (z^α)) := by
  have h1 := ((tendsto_const_nhds (x := z)).add hε).rpow_const (Or.inr hα.le)
  have h2 := hε.rpow_const (Or.inr hα.le)
  simpa only [regularizedRoot, add_zero, Real.zero_rpow (ne_of_gt hα), sub_zero] using h1.sub h2

theorem regularizedRoot_abs_bound (α ε z : ℝ) (hz : 0 ≤ z)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    |regularizedRoot α ε z| ≤ z+3 := by
  have h1 := rpow_le_one_add (z+ε) α (by linarith) hα hα1
  have h2 := Real.rpow_le_one hε.le hε1 hα
  have hh := abs_sub ((z+ε)^α) (ε^α)
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ z+ε) α),
    abs_of_nonneg (Real.rpow_nonneg hε.le α)] at hh
  exact hh.trans (by linarith)

/-- The derivative multiplier is dominated without a positive lower bound on p.
The zero-set derivative property is explicit and used, not silently dropped. -/
theorem regularizedRootGradient_bound (α ε p D : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hp : 0 ≤ p)
    (hzero : p = 0 → D = 0) :
    |regularizedRootGradient α ε p D| ≤ |rootGradient α p D| := by
  by_cases hp0 : p = 0
  · simp [regularizedRootGradient, rootGradient, hzero hp0]
  · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hb := Real.rpow_le_rpow_of_nonpos hpos (by linarith : p ≤ p+ε)
      (by linarith : α-1 ≤ 0)
    simp only [regularizedRootGradient, rootGradient, abs_mul,
      abs_of_nonneg hα.le, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ p+ε) (α-1)),
      abs_of_nonneg (Real.rpow_nonneg hp (α-1))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hα.le) (abs_nonneg D)

theorem regularizedRootGradient_tendsto (α p D : ℝ) (hα : 0 < α)
    (hp : 0 ≤ p) (hzero : p = 0 → D = 0) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => regularizedRootGradient α (ε n) p D) atTop (𝓝 (rootGradient α p D)) := by
  by_cases hp0 : p = 0
  · simp only [regularizedRootGradient, rootGradient, hzero hp0, mul_zero]
    exact tendsto_const_nhds
  · have hh := ((tendsto_const_nhds (x := p)).add hε).rpow_const (p := α-1) (Or.inl (by simpa using hp0))
    simpa only [regularizedRootGradient, rootGradient, add_zero] using
      (hh.const_mul α).mul_const D

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The singular limit of the regularized gradients is strong L¹ on any
measure space, provided the gradient bound already estimated by Holder is
integrable. No finite-measure hypothesis and no common bound on p are used. -/
theorem regularizedRootGradient_L1 (p D : Ω → ℝ) (α : ℝ)
    (hα : 0 < α) (hα1 : α < 1)
    (hp : AEStronglyMeasurable p μ) (hD : AEStronglyMeasurable D μ)
    (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x) (hzero : ∀ᵐ x ∂μ, p x = 0 → D x = 0)
    (hi : Integrable (fun x => rootGradient α (p x) (D x)) μ)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |regularizedRootGradient α (ε n) (p x) (D x)-
      rootGradient α (p x) (D x)| ∂μ) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => regularizedRootGradient α (ε n) (p x) (D x)) μ := by
    exact (((hp.add_const (ε n)).aemeasurable.pow_const (α-1)).aestronglyMeasurable.const_mul α).mul hD
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := fun _ : Ω => (0 : ℝ)) (fun x => 2*|rootGradient α (p x) (D x)|)
    (fun n => ((hm n).sub hi.aestronglyMeasurable).norm)
    (hi.abs.const_mul 2)
    (fun n => by
      filter_upwards [hp0,hzero] with x hx hz
      have hb := regularizedRootGradient_bound α (ε n) (p x) (D x) hα hα1 (hε0 n) hx hz
      simp only [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith))
    (by
      filter_upwards [hp0,hzero] with x hx hz
      have hh := regularizedRootGradient_tendsto α (p x) (D x) hα hx hz ε hε
      simpa using (hh.sub_const (rootGradient α (p x) (D x))).abs)
  simpa only [integral_zero, Pi.sub_apply, Real.norm_eq_abs] using ht
end
end LSV
