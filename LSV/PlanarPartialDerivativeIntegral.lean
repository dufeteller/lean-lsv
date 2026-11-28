import LSV.PlanarPartialDerivativeContinuity
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LSV
noncomputable section

/-- Joint regularity and the actual integrability of the partial
derivatives justify the cubic-weighted product integral. The first product
coordinate is the parameter; the second is the differentiation variable. -/
theorem partial_iteratedFDeriv_cubic_product_integrable
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (k : ℕ)
    (hF : ContDiff ℝ 3 F) (hk : k ≤ 3)
    (hspatial : ∀z : ℝ × ℝ,
      Integrable (iteratedFDeriv ℝ k (fun x => F (x,z))) volume)
    (houter : Integrable (fun z : ℝ × ℝ => ‖z‖^3 *
      ∫x : ℝ × ℝ, ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖) volume) :
    Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ‖w.1‖^3 *
      ‖iteratedFDeriv ℝ k (fun y => F (y,w.1)) w.2‖) (volume.prod volume) := by
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w => ‖w.1‖^3 *
    ‖iteratedFDeriv ℝ k (fun y => F (y,w.1)) w.2‖
  have hderiv : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ‖iteratedFDeriv ℝ k (fun y => F (y,p.2)) p.1‖) :=
    continuous_norm_partial_iteratedFDeriv F 3 k hF hk
  have hswap : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      ‖iteratedFDeriv ℝ k (fun y => F (y,w.1)) w.2‖) :=
    hderiv.comp continuous_swap
  have hweight : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ‖w.1‖^3) :=
    continuous_fst.norm.pow 3
  have hc : Continuous G := hweight.mul hswap
  have hnonneg (w : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ G w :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have hslice (z : ℝ × ℝ) : Integrable (fun x => G (z,x)) volume :=
    (hspatial z).norm.const_mul (‖z‖^3)
  have hnormIntegral (z : ℝ × ℝ) : (∫x : ℝ × ℝ, ‖G (z,x)‖) =
      ‖z‖^3 * ∫x : ℝ × ℝ, ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖ := by
    calc
      _ = ∫x : ℝ × ℝ, G (z,x) := integral_congr_ae
        (ae_of_all _ (fun x => Real.norm_of_nonneg (hnonneg (z,x))))
      _ = _ := MeasureTheory.integral_const_mul (μ := volume) (‖z‖^3)
        (fun x : ℝ × ℝ => ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖)
  have hnormEq : (fun z : ℝ × ℝ => ∫x : ℝ × ℝ, ‖G (z,x)‖) =
      (fun z : ℝ × ℝ => ‖z‖^3 *
        ∫x : ℝ × ℝ, ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖) :=
    funext hnormIntegral
  have hm : AEStronglyMeasurable G (volume.prod volume) := hc.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨ae_of_all _ hslice,?_⟩
  rw [hnormEq]
  exact houter

/-- Fubini for the same genuine partial derivatives. The integrability
premises do not assume a pre-existing product-integrability conclusion. -/
theorem partial_iteratedFDeriv_cubic_product_integral
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (k : ℕ)
    (hF : ContDiff ℝ 3 F) (hk : k ≤ 3)
    (hspatial : ∀z : ℝ × ℝ,
      Integrable (iteratedFDeriv ℝ k (fun x => F (x,z))) volume)
    (houter : Integrable (fun z : ℝ × ℝ => ‖z‖^3 *
      ∫x : ℝ × ℝ, ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖) volume) :
    (∫w : (ℝ × ℝ) × (ℝ × ℝ), ‖w.1‖^3 *
      ‖iteratedFDeriv ℝ k (fun y => F (y,w.1)) w.2‖ ∂volume.prod volume) =
      ∫z : ℝ × ℝ, ‖z‖^3 *
        ∫x : ℝ × ℝ, ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖ := by
  have hi := partial_iteratedFDeriv_cubic_product_integrable F k hF hk hspatial houter
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ (fun z : ℝ × ℝ =>
    MeasureTheory.integral_const_mul (μ := volume) (‖z‖^3)
      (fun x : ℝ × ℝ => ‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖)))

end
end LSV
