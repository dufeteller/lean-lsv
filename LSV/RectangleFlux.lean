import LSV.ConditionalDifferentiation
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrations on a fundamental rectangle use ordinary Lebesgue measure,
not normalised Haar measure. Smooth periodic lifts supply all the continuity
and HasDerivAt assumptions below. No solution of the PDE is assumed. -/

open MeasureTheory Set

namespace LSV

noncomputable def rectIntegral (Lx Ly : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Icc 0 Lx, ∫ y in Icc 0 Ly, F x y

theorem continuous_rect_integrable (Lx Ly : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly))) := by
  rw [Measure.prod_restrict]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem rectIntegral_swap (Lx Ly : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    rectIntegral Lx Ly F = rectIntegral Ly Lx (fun y x => F x y) :=
  integral_integral_swap (continuous_rect_integrable Lx Ly F hF)

theorem rectIntegral_add (Lx Ly : ℝ) (F G : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    rectIntegral Lx Ly (fun x y => F x y+G x y) =
      rectIntegral Lx Ly F+rectIntegral Lx Ly G := by
  exact integral_integral_add
    (continuous_rect_integrable Lx Ly F hF)
    (continuous_rect_integrable Lx Ly G hG)

theorem rectIntegral_const_mul (Lx Ly c : ℝ) (F : ℝ → ℝ → ℝ) :
    rectIntegral Lx Ly (fun x y => c*F x y) = c*rectIntegral Lx Ly F := by
  simp only [rectIntegral, integral_const_mul]

theorem periodic_ibp_Icc (F Fx G Gx : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : Function.Periodic F L) (hG : Function.Periodic G L)
    (hdF : ∀ x, HasDerivAt F (Fx x) x)
    (hdG : ∀ x, HasDerivAt G (Gx x) x)
    (hcF : Continuous Fx) (hcG : Continuous Gx) :
    (∫ x in Icc 0 L, F x*Gx x) = -(∫ x in Icc 0 L, Fx x*G x) := by
  have hi := periodic_integration_by_parts F Fx G Gx L 0 hF hG hdF hdG hcF hcG
  simpa only [zero_add, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL] using hi

/-- Genuine integration by parts in the price coordinate on a rectangle.
Fubini is proved applicable from continuity on the compact rectangle. -/
theorem rectangle_ibp_x
    (F Fx G Gx : ℝ → ℝ → ℝ) (Lx Ly : ℝ) (hLx : 0 ≤ Lx)
    (hF : Continuous (Function.uncurry F)) (hFx : Continuous (Function.uncurry Fx))
    (hG : Continuous (Function.uncurry G)) (hGx : Continuous (Function.uncurry Gx))
    (hpF : ∀ y, Function.Periodic (fun x => F x y) Lx)
    (hpG : ∀ y, Function.Periodic (fun x => G x y) Lx)
    (hdF : ∀ x y, HasDerivAt (fun s => F s y) (Fx x y) x)
    (hdG : ∀ x y, HasDerivAt (fun s => G s y) (Gx x y) x) :
    rectIntegral Lx Ly (fun x y => F x y*Gx x y) =
      -rectIntegral Lx Ly (fun x y => Fx x y*G x y) := by
  rw [rectIntegral_swap Lx Ly (fun x y => F x y*Gx x y) (hF.mul hGx),
    rectIntegral_swap Lx Ly (fun x y => Fx x y*G x y) (hFx.mul hG)]
  unfold rectIntegral
  calc
    _ = ∫ y in Icc 0 Ly, -(∫ x in Icc 0 Lx, Fx x y*G x y) := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact periodic_ibp_Icc _ _ _ _ Lx hLx (hpF y) (hpG y)
        (fun x => hdF x y) (fun x => hdG x y)
        (hFx.comp (continuous_id.prodMk continuous_const))
        (hGx.comp (continuous_id.prodMk continuous_const))
    _ = _ := integral_neg _

/-- Genuine integration by parts in the factor coordinate. -/
theorem rectangle_ibp_y
    (F Fy G Gy : ℝ → ℝ → ℝ) (Lx Ly : ℝ) (hLy : 0 ≤ Ly)
    (hFy : Continuous (Function.uncurry Fy)) (hGy : Continuous (Function.uncurry Gy))
    (hpF : ∀ x, Function.Periodic (F x) Ly)
    (hpG : ∀ x, Function.Periodic (G x) Ly)
    (hdF : ∀ x y, HasDerivAt (F x) (Fy x y) y)
    (hdG : ∀ x y, HasDerivAt (G x) (Gy x y) y) :
    rectIntegral Lx Ly (fun x y => F x y*Gy x y) =
      -rectIntegral Lx Ly (fun x y => Fy x y*G x y) := by
  unfold rectIntegral
  calc
    _ = ∫ x in Icc 0 Lx, -(∫ y in Icc 0 Ly, Fy x y*G x y) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact periodic_ibp_Icc _ _ _ _ Ly hLy (hpF x) (hpG x)
        (hdF x) (hdG x)
        (hFy.comp (continuous_const.prodMk continuous_id))
        (hGy.comp (continuous_const.prodMk continuous_id))
    _ = _ := integral_neg _

/-- Differential-field data for a divergence. These fields specify actual
first derivatives, continuity and periodicity, never integrated flux formulas. -/
structure PeriodicDivergenceData (Lx Ly : ℝ) where
  z : ℝ → ℝ → ℝ
  zx : ℝ → ℝ → ℝ
  zy : ℝ → ℝ → ℝ
  X : ℝ → ℝ → ℝ
  Xx : ℝ → ℝ → ℝ
  Y : ℝ → ℝ → ℝ
  Yy : ℝ → ℝ → ℝ
  C : ℝ → ℝ → ℝ
  Cx : ℝ → ℝ → ℝ
  hz : Continuous (Function.uncurry z)
  hzx : Continuous (Function.uncurry zx)
  hzy : Continuous (Function.uncurry zy)
  hX : Continuous (Function.uncurry X)
  hXx : Continuous (Function.uncurry Xx)
  hY : Continuous (Function.uncurry Y)
  hYy : Continuous (Function.uncurry Yy)
  hC : Continuous (Function.uncurry C)
  hCx : Continuous (Function.uncurry Cx)
  pzx : ∀ y, Function.Periodic (fun x => z x y) Lx
  pzy : ∀ x, Function.Periodic (z x) Ly
  pX : ∀ y, Function.Periodic (fun x => X x y) Lx
  pY : ∀ x, Function.Periodic (Y x) Ly
  pC : ∀ y, Function.Periodic (fun x => C x y) Lx
  dzx : ∀ x y, HasDerivAt (fun s => z s y) (zx x y) x
  dzy : ∀ x y, HasDerivAt (z x) (zy x y) y
  dX : ∀ x y, HasDerivAt (fun s => X s y) (Xx x y) x
  dY : ∀ x y, HasDerivAt (Y x) (Yy x y) y
  dC : ∀ x y, HasDerivAt (fun s => C s y) (Cx x y) x

/-- Raw entropy pairing, with all integrations by parts proved.
For LSV: z=log(p/q), X=(∂x(awp)+awp)/2,
Y=∂y(η²p)/2-bp, C=∂y(ρη√(aw)p).
The construction of these fields from smooth LSV data is a separate bridge. -/
theorem divergence_entropy_pairing (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (d : PeriodicDivergenceData Lx Ly) :
    rectIntegral Lx Ly (fun x y => d.z x y*(d.Xx x y+d.Yy x y+d.Cx x y)) =
      -rectIntegral Lx Ly (fun x y => d.zx x y*d.X x y) -
      rectIntegral Lx Ly (fun x y => d.zy x y*d.Y x y) -
      rectIntegral Lx Ly (fun x y => d.zx x y*d.C x y) := by
  have hx := rectangle_ibp_x d.z d.zx d.X d.Xx Lx Ly hLx
    d.hz d.hzx d.hX d.hXx d.pzx d.pX d.dzx d.dX
  have hy := rectangle_ibp_y d.z d.zy d.Y d.Yy Lx Ly hLy
    d.hzy d.hYy d.pzy d.pY d.dzy d.dY
  have hc := rectangle_ibp_x d.z d.zx d.C d.Cx Lx Ly hLx
    d.hz d.hzx d.hC d.hCx d.pzx d.pC d.dzx d.dC
  have he : (fun x y => d.z x y*(d.Xx x y+d.Yy x y+d.Cx x y)) =
      (fun x y => (d.z x y*d.Xx x y+d.z x y*d.Yy x y)+d.z x y*d.Cx x y) := by
    funext x y
    ring
  rw [he, rectIntegral_add Lx Ly
      (fun x y => d.z x y*d.Xx x y+d.z x y*d.Yy x y)
      (fun x y => d.z x y*d.Cx x y) ((d.hz.mul d.hXx).add (d.hz.mul d.hYy))
      (d.hz.mul d.hCx),
    rectIntegral_add Lx Ly (fun x y => d.z x y*d.Xx x y)
      (fun x y => d.z x y*d.Yy x y) (d.hz.mul d.hXx) (d.hz.mul d.hYy), hx, hy, hc]
  ring

end LSV
