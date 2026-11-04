import LSV.FactorFlux
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Set

namespace LSV

/-- Actual y derivative of the mixed LSV coefficient at fixed x.
c=a/M is positive and constant in y. No derivative in x of ρ is used. -/
theorem mixed_coefficient_derivative
    (p V η ρ : ℝ → ℝ) (py Vy ηy ρy c y : ℝ)
    (hc : 0 < c) (hp : 0 < p y) (hV : 0 < V y)
    (hdp : HasDerivAt p py y) (hdV : HasDerivAt V Vy y)
    (hdη : HasDerivAt η ηy y) (hdρ : HasDerivAt ρ ρy y) :
    HasDerivAt (fun s => ρ s*η s*Real.sqrt (c*V s)*p s)
      (Real.sqrt (c*V y)*p y*
        (ρ y*η y*(py/p y)+ρ y*ηy+η y*ρy+ρ y*η y/2*(Vy/V y))) y := by
  have hcv : 0 < c*V y := mul_pos hc hV
  have hs : Real.sqrt (c*V y) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hcv)
  have hnorm : c*Vy/(2*Real.sqrt (c*V y)) =
      Real.sqrt (c*V y)*Vy/(2*V y) := by
    calc
      _ = (Real.sqrt (c*V y)^2/V y)*Vy/(2*Real.sqrt (c*V y)) := by
        rw [Real.sq_sqrt (le_of_lt hcv)]
        field_simp
      _ = _ := by field_simp <;> ring
  have hds := (hdV.const_mul c).sqrt (ne_of_gt hcv)
  rw [hnorm] at hds
  convert ((hdρ.mul hdη).mul hds).mul hdp using 1
  · simp only [Pi.mul_apply]
    field_simp [ne_of_gt hp]
    <;> ring

/-- Mixed flux integration by parts and centering on the whole rectangle.
Both ∂x Cy=Cxy and ∂y C=Cy are actual derivatives. No vanished integral or
mixed-flux formula is assumed. m depends on x only. -/
theorem mixed_entropy_flux
    (z zx C Cy Cxy : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hz : Continuous (Function.uncurry z)) (hzx : Continuous (Function.uncurry zx))
    (hCy : Continuous (Function.uncurry Cy)) (hCxy : Continuous (Function.uncurry Cxy))
    (hpz : ∀ y, Function.Periodic (fun x => z x y) Lx)
    (hpCy : ∀ y, Function.Periodic (fun x => Cy x y) Lx)
    (hpC : ∀ x, Function.Periodic (C x) Ly)
    (hdz : ∀ x y, HasDerivAt (fun s => z s y) (zx x y) x)
    (hdCy : ∀ x y, HasDerivAt (fun s => Cy s y) (Cxy x y) x)
    (hdC : ∀ x y, HasDerivAt (C x) (Cy x y) y) :
    rectIntegral Lx Ly (fun x y => z x y*Cxy x y) =
      -rectIntegral Lx Ly (fun x y => (zx x y-m x)*Cy x y) := by
  have hcC : Continuous (Function.uncurry Cy) := hCy
  have hi := rectangle_ibp_x z zx Cy Cxy Lx Ly hLx hz hzx hcC hCxy hpz hpCy hdz hdCy
  have he : rectIntegral Lx Ly (fun x y => zx x y*Cy x y) =
      rectIntegral Lx Ly (fun x y => (zx x y-m x)*Cy x y) := by
    unfold rectIntegral
    apply integral_congr_ae
    filter_upwards [] with x
    have hh := mixed_flux_periodic_centering (zx x) (C x) (Cy x) (m x) Ly 0
      (hzx.comp (continuous_const.prodMk continuous_id)) (hpC x) (hdC x)
      (hCy.comp (continuous_const.prodMk continuous_id))
    simpa only [zero_add, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hLy] using hh
  rw [he] at hi
  exact hi

end LSV
