import LSV.Entropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Periodic lifts represent functions on a fixed circle. All derivatives below
are genuine HasDerivAt propositions. Periodicity supplies the boundary
cancellation; it is not supplied as an integral identity.
-/

open MeasureTheory Set

namespace LSV

/-- A genuine derivative inherits the period of its primitive. -/
theorem derivative_periodic (F Fx : ℝ → ℝ) (L : ℝ)
    (hF : Function.Periodic F L) (hd : ∀ x, HasDerivAt F (Fx x) x) :
    Function.Periodic Fx L := by
  intro x
  have hh := (hd (x+L)).comp x ((hasDerivAt_id x).add_const L)
  have he : (fun s => F (s+L)) = F := funext hF
  simp only [mul_one, Function.comp_def, id_eq] at hh
  rw [he] at hh
  exact hh.unique (hd x)

private theorem mul_interval_integrable (f g : ℝ → ℝ) (a b : ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun x => f x*g x) volume a b :=
  (hf.mul hg).intervalIntegrable a b

/-- FTC on one period: no unproved zero-integral premise. -/
theorem integral_periodic_derivative
    (F F' : ℝ → ℝ) (L a : ℝ)
    (hF : Function.Periodic F L)
    (hd : ∀ x, HasDerivAt F (F' x) x) (hc : Continuous F') :
    (∫ x in a..a+L, F' x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable a (a+L))]
  rw [hF a]
  ring

/-- Integration by parts on a circle, derived from the interval theorem. -/
theorem periodic_integration_by_parts
    (F F' G G' : ℝ → ℝ) (L a : ℝ)
    (hF : Function.Periodic F L) (hG : Function.Periodic G L)
    (hdF : ∀ x, HasDerivAt F (F' x) x)
    (hdG : ∀ x, HasDerivAt G (G' x) x)
    (hcF : Continuous F') (hcG : Continuous G') :
    (∫ x in a..a+L, F x * G' x) =
      -(∫ x in a..a+L, F' x * G x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hdF x) (fun x _ => hdG x)
    (hcF.intervalIntegrable a (a+L)) (hcG.intervalIntegrable a (a+L))]
  rw [hF a, hG a]
  ring

/-- Pure price flux, before expanding the calibrated coefficient.
P is awp and z is log(p/q) when applied to the book. -/
theorem price_flux_integration_by_parts
    (z z' P P' P'' : ℝ → ℝ) (L a : ℝ)
    (hz : Function.Periodic z L) (hP : Function.Periodic P L)
    (hP' : Function.Periodic P' L)
    (hdz : ∀ x, HasDerivAt z (z' x) x)
    (hdP : ∀ x, HasDerivAt P (P' x) x)
    (hdP' : ∀ x, HasDerivAt P' (P'' x) x)
    (hcz : Continuous z') (hcP : Continuous P') (hcP' : Continuous P'') :
    (∫ x in a..a+L, z x * ((P'' x + P' x)/2)) =
      -(1/2:ℝ)*(∫ x in a..a+L, z' x * (P' x + P x)) := by
  have hzC : Continuous z := continuous_iff_continuousAt.mpr (fun x => (hdz x).continuousAt)
  have hPC : Continuous P := continuous_iff_continuousAt.mpr (fun x => (hdP x).continuousAt)
  have h1 := periodic_integration_by_parts z z' P' P'' L a hz hP' hdz hdP' hcz hcP'
  have h2 := periodic_integration_by_parts z z' P P' L a hz hP hdz hdP hcz hcP
  have he : (fun x => z x*((P'' x+P' x)/2)) =
      (fun x => (z x*P'' x+z x*P' x)/2) := by funext x; ring
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_add (mul_interval_integrable z P'' a (a+L) hzC hcP')
      (mul_interval_integrable z P' a (a+L) hzC hcP), h1, h2]
  rw [show (fun x => z' x*(P' x+P x)) =
    (fun x => z' x*P' x+z' x*P x) by funext x; ring,
    intervalIntegral.integral_add (mul_interval_integrable z' P' a (a+L) hcz hcP)
      (mul_interval_integrable z' P a (a+L) hcz hPC)]
  ring

/-- Factor flux: G=η²p and H=bp in the book. -/
theorem factor_flux_integration_by_parts
    (z z' G G' G'' H H' : ℝ → ℝ) (L a : ℝ)
    (hz : Function.Periodic z L) (hG' : Function.Periodic G' L)
    (hH : Function.Periodic H L)
    (hdz : ∀ y, HasDerivAt z (z' y) y)
    (hdG' : ∀ y, HasDerivAt G' (G'' y) y)
    (hdH : ∀ y, HasDerivAt H (H' y) y)
    (hcz : Continuous z') (hcG' : Continuous G'') (hcH : Continuous H') :
    (∫ y in a..a+L, z y*(G'' y/2-H' y)) =
      -(1/2:ℝ)*(∫ y in a..a+L, z' y*G' y) +
        (∫ y in a..a+L, z' y*H y) := by
  have hzC : Continuous z := continuous_iff_continuousAt.mpr (fun y => (hdz y).continuousAt)
  have h1 := periodic_integration_by_parts z z' G' G'' L a hz hG' hdz hdG' hcz hcG'
  have h2 := periodic_integration_by_parts z z' H H' L a hz hH hdz hdH hcz hcH
  rw [show (fun y => z y*(G'' y/2-H' y)) =
    (fun y => (z y*G'' y)/2-z y*H' y) by funext y; ring,
    intervalIntegral.integral_sub ((mul_interval_integrable z G'' a (a+L) hzC hcG').div_const 2)
      (mul_interval_integrable z H' a (a+L) hzC hcH),
    intervalIntegral.integral_div, h1, h2]
  ring

/-- Periodic cancellation removes the conditional mean in the mixed flux. -/
theorem mixed_flux_periodic_centering
    (f C C' : ℝ → ℝ) (m L a : ℝ)
    (hf : Continuous f) (hC : Function.Periodic C L)
    (hdC : ∀ y, HasDerivAt C (C' y) y) (hcC : Continuous C') :
    (∫ y in a..a+L, f y*C' y) =
      (∫ y in a..a+L, (f y-m)*C' y) := by
  have hz := integral_periodic_derivative C C' L a hC hdC hcC
  rw [show (fun y => (f y-m)*C' y) =
    (fun y => f y*C' y-m*C' y) by funext y; ring,
    intervalIntegral.integral_sub (mul_interval_integrable f C' a (a+L) hf hcC)
      (mul_interval_integrable (fun _ => m) C' a (a+L) continuous_const hcC),
    intervalIntegral.integral_const_mul, hz]
  ring

/-- Actual logarithmic score of a quotient, not an abstract score variable. -/
theorem log_quotient_derivative
    (p q : ℝ → ℝ) (px qx x : ℝ)
    (hp : HasDerivAt p px x) (hq : HasDerivAt q qx x)
    (hpp : 0 < p x) (hqp : 0 < q x) :
    HasDerivAt (fun s => Real.log (p s / q s)) (px/p x-qx/q x) x := by
  have hq0 := ne_of_gt hqp
  have hp0 := ne_of_gt hpp
  have hh := (hp.div hq hq0).log (div_ne_zero hp0 hq0)
  convert hh using 1 <;> simp only [Pi.div_apply] <;> field_simp <;> ring

end LSV
