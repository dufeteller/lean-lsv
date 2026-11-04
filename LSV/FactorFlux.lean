import LSV.RectangleFlux

open MeasureTheory

namespace LSV

/-- The pure factor formula of the book from genuine derivatives and
periodic integration by parts. No formula for Iy is an input.
At fixed x, q is a positive constant. Gyy is the actual second derivative
of η²p, specified as the derivative of its explicit first derivative. -/
theorem factor_entropy_flux
    (p py η ηy b byder Gyy : ℝ → ℝ) (q L a : ℝ)
    (hq : 0 < q) (hpp : ∀ y, 0 < p y) (hηp : ∀ y, 0 < η y)
    (hp : Function.Periodic p L) (hpy : Function.Periodic py L)
    (hη : Function.Periodic η L) (hηy : Function.Periodic ηy L)
    (hb : Function.Periodic b L)
    (hdp : ∀ y, HasDerivAt p (py y) y)
    (hdη : ∀ y, HasDerivAt η (ηy y) y)
    (hdb : ∀ y, HasDerivAt b (byder y) y)
    (hdG : ∀ y, HasDerivAt (fun s => 2*η s*ηy s*p s+(η s)^2*py s) (Gyy y) y)
    (hcpy : Continuous py) (hcηy : Continuous ηy)
    (hcby : Continuous byder) (hcGyy : Continuous Gyy) :
    (∫ y in a..a+L, Real.log (p y/q)*
      (Gyy y/2-(byder y*p y+b y*py y))) =
    (∫ y in a..a+L,
      -(1/2:ℝ)*p y*(η y*(py y/p y))^2 +
        p y*η y*(py y/p y)*(b y/η y-ηy y)) := by
  have hcp : Continuous p := continuous_iff_continuousAt.mpr (fun y => (hdp y).continuousAt)
  have hcη : Continuous η := continuous_iff_continuousAt.mpr (fun y => (hdη y).continuousAt)
  have hcb : Continuous b := continuous_iff_continuousAt.mpr (fun y => (hdb y).continuousAt)
  let z := fun y => Real.log (p y/q)
  let g := fun y => py y/p y
  let Gy := fun y => 2*η y*ηy y*p y+(η y)^2*py y
  let H := fun y => b y*p y
  let Hy := fun y => byder y*p y+b y*py y
  have hcg : Continuous g := hcpy.div hcp (fun y => ne_of_gt (hpp y))
  have hcGy : Continuous Gy := by dsimp [Gy]; fun_prop
  have hcH : Continuous H := hcb.mul hcp
  have hcHy : Continuous Hy := (hcby.mul hcp).add (hcb.mul hcpy)
  have hdz : ∀ y, HasDerivAt z (g y) y := by
    intro y
    simpa [z,g] using log_quotient_derivative p (fun _ => q) (py y) 0 y
      (hdp y) (hasDerivAt_const y q) (hpp y) hq
  have hpz : Function.Periodic z L := by intro y; dsimp [z]; rw [hp y]
  have hpGy : Function.Periodic Gy L := by
    intro y
    dsimp [Gy]
    rw [hp y, hpy y, hη y, hηy y]
  have hpH : Function.Periodic H L := by intro y; dsimp [H]; rw [hb y,hp y]
  have hdH : ∀ y, HasDerivAt H (Hy y) y := fun y => (hdb y).mul (hdp y)
  have hi := factor_flux_integration_by_parts z g (fun y => (η y)^2*p y)
    Gy Gyy H Hy L a hpz hpGy hpH hdz hdG hdH hcg hcGyy hcHy
  have hpoint : (fun y => -(1/2:ℝ)*p y*(η y*(py y/p y))^2+
      p y*η y*(py y/p y)*(b y/η y-ηy y)) =
      (fun y => -(1/2:ℝ)*(g y*Gy y)+g y*H y) := by
    funext y
    dsimp [g,Gy,H]
    field_simp [ne_of_gt (hpp y), ne_of_gt (hηp y)]
    <;> ring
  change (∫ y in a..a+L, z y*(Gyy y/2-Hy y)) = _
  rw [hi, hpoint]
  have h1 : IntervalIntegrable (fun y => -(1/2:ℝ)*(g y*Gy y)) volume a (a+L) :=
    ((hcg.mul hcGy).const_mul (-(1/2:ℝ))).intervalIntegrable a (a+L)
  have h2 : IntervalIntegrable (fun y => g y*H y) volume a (a+L) :=
    (hcg.mul hcH).intervalIntegrable a (a+L)
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]

end LSV
