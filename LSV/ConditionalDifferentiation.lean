import LSV.PeriodicCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded

/-!
Differentiation under a conditional integral on a compact factor interval.
No dominating function is postulated: continuity of the partial derivative
on a compact rectangle produces it. This is a fixed-time spatial argument.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace LSV

/-- Compact spatial Leibniz rule, for jointly C¹ functions written using
their actual x partial derivative. The book's smooth periodic lifts satisfy
these assumptions; no time regularity or global derivative bound is required. -/
theorem hasDerivAt_integral_Icc
    (F Fx : ℝ → ℝ → ℝ) (a b x₀ : ℝ)
    (hc : Continuous (Function.uncurry F))
    (hcx : Continuous (Function.uncurry Fx))
    (hd : ∀ x y, HasDerivAt (fun s => F s y) (Fx x y) x) :
    HasDerivAt (fun x => ∫ y in Icc a b, F x y)
      (∫ y in Icc a b, Fx x₀ y) x₀ := by
  have hs : Icc (x₀-1) (x₀+1) ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcx.continuousOn : ContinuousOn (Function.uncurry Fx)
      (Icc (x₀-1) (x₀+1) ×ˢ Icc a b))
  have hFy (x : ℝ) : Continuous (F x) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hFxy (x : ℝ) : Continuous (Fx x) :=
    hcx.comp (continuous_const.prodMk continuous_id)
  have hbound : ∀ᵐ y ∂volume.restrict (Icc a b),
      ∀ x ∈ Icc (x₀-1) (x₀+1), ‖Fx x y‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    intro x hx
    exact hC (x,y) ⟨hx,hy⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc a b)) (bound := fun _ => C) hs
    (Eventually.of_forall (fun x => (hFy x).aestronglyMeasurable))
    (hFy x₀).integrableOn_Icc (hFxy x₀).aestronglyMeasurable
    hbound (integrable_const C)
    (Eventually.of_forall (fun y x _ => hd x y))).2

/-- The same rule in the book's (unnormalised) interval-integral notation. -/
theorem hasDerivAt_integral_period
    (F Fx : ℝ → ℝ → ℝ) (L a x₀ : ℝ) (hL : 0 ≤ L)
    (hc : Continuous (Function.uncurry F))
    (hcx : Continuous (Function.uncurry Fx))
    (hd : ∀ x y, HasDerivAt (fun s => F s y) (Fx x y) x) :
    HasDerivAt (fun x => ∫ y in a..a+L, F x y)
      (∫ y in a..a+L, Fx x₀ y) x₀ := by
  have hh := hasDerivAt_integral_Icc F Fx a (a+L) x₀ hc hcx hd
  simpa only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show a ≤ a+L by linarith)] using hh

/-- Positive continuous density gives a positive marginal on a nonzero period. -/
theorem positive_period_integral (F : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hc : Continuous F) (hp : ∀ y, 0 < F y) :
    0 < ∫ y in (0:ℝ)..L, F y := by
  exact intervalIntegral.integral_pos hL hc.continuousOn
    (fun y _ => le_of_lt (hp y)) ⟨0, ⟨le_rfl, le_of_lt hL⟩, hp 0⟩

/-- The un-tilted score really has zero conditional mean when the marginal
and its derivative are their conditional integrals. No mean-zero premise. -/
theorem conditional_score_mean_zero
    (p px : ℝ → ℝ) (L : ℝ) (hp : Continuous p) (hpx : Continuous px)
    (hpp : ∀ y, p y ≠ 0) (hQ : (∫ y in (0:ℝ)..L, p y) ≠ 0) :
    (∫ y in (0:ℝ)..L, (p y/(∫ z in (0:ℝ)..L, p z))*
      (px y/p y-(∫ z in (0:ℝ)..L, px z)/(∫ z in (0:ℝ)..L, p z))) = 0 := by
  let Q := ∫ z in (0:ℝ)..L, p z
  let Qx := ∫ z in (0:ℝ)..L, px z
  have he : (fun y => (p y/Q)*(px y/p y-Qx/Q)) =
      (fun y => px y/Q-(Qx/Q)*(p y/Q)) := by
    funext y
    field_simp [hpp y, show Q ≠ 0 from hQ]
    <;> ring
  change (∫ y in (0:ℝ)..L, (p y/Q)*(px y/p y-Qx/Q)) = 0
  have hi1 : IntervalIntegrable (fun y => px y/Q) volume 0 L :=
    (hpx.div_const Q).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun y => (Qx/Q)*(p y/Q)) volume 0 L :=
    ((hp.div_const Q).const_mul (Qx/Q)).intervalIntegrable 0 L
  rw [he, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_div]
  change Qx/Q-(Qx/Q)*(Q/Q) = 0
  rw [div_self hQ]
  ring

/-- The two tilted conditional means are computed, not postulated.
Q and R are unnormalised integrals of p and Vp. -/
theorem tilted_means_formula
    (p V px Vx : ℝ → ℝ) (L Qx : ℝ)
    (hp : Continuous p) (hV : Continuous V)
    (hpx : Continuous px) (hVx : Continuous Vx)
    (hpp : ∀ y, p y ≠ 0) (hVp : ∀ y, V y ≠ 0)
    (hQ : (∫ y in (0:ℝ)..L, p y) ≠ 0)
    (hR : (∫ y in (0:ℝ)..L, V y*p y) ≠ 0) :
    (∫ y in (0:ℝ)..L,
      (V y*p y/(∫ z in (0:ℝ)..L, V z*p z)) *
        (px y/p y-Qx/(∫ z in (0:ℝ)..L, p z))) +
    (∫ y in (0:ℝ)..L,
      (V y*p y/(∫ z in (0:ℝ)..L, V z*p z))*(Vx y/V y)) =
      (∫ y in (0:ℝ)..L, Vx y*p y+V y*px y) /
        (∫ y in (0:ℝ)..L, V y*p y) - Qx/(∫ y in (0:ℝ)..L, p y) := by
  let Q := ∫ y in (0:ℝ)..L, p y
  let R := ∫ y in (0:ℝ)..L, V y*p y
  change (∫ y in (0:ℝ)..L, (V y*p y/R)*(px y/p y-Qx/Q)) +
    (∫ y in (0:ℝ)..L, (V y*p y/R)*(Vx y/V y)) =
    (∫ y in (0:ℝ)..L, Vx y*p y+V y*px y)/R-Qx/Q
  have he1 : (fun y => (V y*p y/R)*(px y/p y-Qx/Q)) =
      (fun y => V y*px y/R-(Qx/Q)*(V y*p y/R)) := by
    funext y
    field_simp [hpp y]
    <;> ring
  have he2 : (fun y => (V y*p y/R)*(Vx y/V y)) =
      (fun y => Vx y*p y/R) := by
    funext y
    field_simp [hVp y]
    <;> ring
  have hint1 : IntervalIntegrable (fun y => V y*px y/R) volume 0 L :=
    ((hV.mul hpx).div_const R).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun y => (Qx/Q)*(V y*p y/R)) volume 0 L :=
    (((hV.mul hp).div_const R).const_mul (Qx/Q)).intervalIntegrable 0 L
  have hint3 : IntervalIntegrable (fun y => Vx y*p y) volume 0 L :=
    (hVx.mul hp).intervalIntegrable 0 L
  have hint4 : IntervalIntegrable (fun y => V y*px y) volume 0 L :=
    (hV.mul hpx).intervalIntegrable 0 L
  rw [he1, he2, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_add hint3 hint4]
  change _ - (Qx/Q)*(R/R) + _ = _
  rw [div_self hR]
  ring

/-- The book's ∂x log M = m+n with M=∫Vp/∫p. Both conditional
means are the explicit integrals from the book, including Vx/V. -/
theorem conditional_log_moment_derivative
    (p V px Vx : ℝ → ℝ → ℝ) (L x₀ : ℝ) (hL : 0 < L)
    (hp : Continuous (Function.uncurry p))
    (hV : Continuous (Function.uncurry V))
    (hpx : Continuous (Function.uncurry px))
    (hVx : Continuous (Function.uncurry Vx))
    (hdp : ∀ x y, HasDerivAt (fun s => p s y) (px x y) x)
    (hdV : ∀ x y, HasDerivAt (fun s => V s y) (Vx x y) x)
    (hpp : ∀ x y, 0 < p x y) (hVp : ∀ x y, 0 < V x y) :
    HasDerivAt
      (fun x => Real.log ((∫ y in (0:ℝ)..L, V x y*p x y) /
        (∫ y in (0:ℝ)..L, p x y)))
      ((∫ y in (0:ℝ)..L,
        (V x₀ y*p x₀ y/(∫ z in (0:ℝ)..L, V x₀ z*p x₀ z))*
          (px x₀ y/p x₀ y-(∫ z in (0:ℝ)..L, px x₀ z)/(∫ z in (0:ℝ)..L, p x₀ z))) +
       (∫ y in (0:ℝ)..L,
        (V x₀ y*p x₀ y/(∫ z in (0:ℝ)..L, V x₀ z*p x₀ z))*(Vx x₀ y/V x₀ y))) x₀ := by
  have hpy : Continuous (p x₀) := hp.comp (continuous_const.prodMk continuous_id)
  have hVy : Continuous (V x₀) := hV.comp (continuous_const.prodMk continuous_id)
  have hpxy : Continuous (px x₀) := hpx.comp (continuous_const.prodMk continuous_id)
  have hVxy : Continuous (Vx x₀) := hVx.comp (continuous_const.prodMk continuous_id)
  have hq := hasDerivAt_integral_period p px L 0 x₀ (le_of_lt hL) hp hpx hdp
  have hA := hasDerivAt_integral_period (fun x y => V x y*p x y)
    (fun x y => Vx x y*p x y+V x y*px x y) L 0 x₀ (le_of_lt hL)
    (hV.mul hp) ((hVx.mul hp).add (hV.mul hpx))
    (fun x y => (hdV x y).mul (hdp x y))
  simp only [zero_add] at hq hA
  have hqpos := positive_period_integral (p x₀) L hL hpy (hpp x₀)
  have hApos := positive_period_integral (fun y => V x₀ y*p x₀ y) L hL
    (hVy.mul hpy) (fun y => mul_pos (hVp x₀ y) (hpp x₀ y))
  have hm := tilted_means_formula (p x₀) (V x₀) (px x₀) (Vx x₀) L
    (∫ z in (0:ℝ)..L, px x₀ z) hpy hVy hpxy hVxy
    (fun y => ne_of_gt (hpp x₀ y)) (fun y => ne_of_gt (hVp x₀ y))
    (ne_of_gt hqpos) (ne_of_gt hApos)
  rw [hm]
  exact log_quotient_derivative _ _ _ _ x₀ hA hq hApos hqpos

end LSV
