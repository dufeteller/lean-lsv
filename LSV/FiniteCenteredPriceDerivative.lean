import LSV.FiniteFactorDissipationDual

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace TorusLSVData

def calibratedDensity (d : TorusLSVData) (z : ℝ × ℝ) : ℝ := d.w z*d.p z
def centeredPriceShift (d : TorusLSVData) (z : ℝ × ℝ) : ℝ := d.S z.1+d.ellX z-d.n z.1

theorem smooth_calibratedDensity (d : TorusLSVData) : ContDiff ℝ ∞ d.calibratedDensity :=
  d.smooth_w.mul d.sp

theorem per_calibratedDensity (d : TorusLSVData) : PeriodicXY d.calibratedDensity d.Lx d.Ly :=
  ⟨fun y => (d.per_w.1 y).mul (d.per_p.1 y),
   fun x => (d.per_w.2 x).mul (d.per_p.2 x)⟩

/-- Exact bridge from the smooth centered price score to a derivative of the
actual calibrated density. The derivative of M is proved in the base data. -/
theorem calibratedDensity_centered_derivative (d : TorusLSVData) (z : ℝ × ℝ) :
    partialX d.calibratedDensity z-d.centeredPriceShift z*d.calibratedDensity z =
      d.calibratedDensity z*(d.f z-d.m z.1) := by
  rcases z with ⟨x,y⟩
  have hd := calibrated_price_derivative (fun _ => 1) (fun s => d.V (s,y))
    (fun s => d.p (s,y)) d.M 0 (partialX d.V (x,y)) (partialX d.p (x,y))
    (deriv d.M x) (d.q x) (deriv d.q x) x
    (ne_of_gt (d.pp (x,y))) (ne_of_gt (d.pV (x,y)))
    (ne_of_gt (d.M_pos x)) (ne_of_gt (d.q_pos x)) (hasDerivAt_const x 1)
    (smooth_slice_derivative_x _ d.sV x y) (smooth_slice_derivative_x _ d.sp x y)
    ((d.smooth_M.differentiable (by simp) x).hasDerivAt)
  have he : (fun s => (1:ℝ)*d.V (s,y)*d.p (s,y)/d.M s)=
      (fun s => d.calibratedDensity (s,y)) := by
    funext s; dsimp [calibratedDensity,w]; ring
  rw [he] at hd
  have hder := (smooth_slice_derivative_x _ d.smooth_calibratedDensity x y).unique hd
  rw [hder,d.log_M_deriv,d.f_formula]
  dsimp [centeredPriceShift,calibratedDensity,w,S,ellX]
  ring

theorem calibratedDensity_centered_energy (d : TorusLSVData) (z : ℝ × ℝ) :
    (partialX d.calibratedDensity z-d.centeredPriceShift z*d.calibratedDensity z)^2 /
      (d.calibratedDensity z/d.a z.1)=d.p z*(d.A z)^2 := by
  rw [d.calibratedDensity_centered_derivative]
  dsimp [calibratedDensity,A,aw]
  simp only [mul_pow,Real.sq_sqrt (mul_pos (d.pa z.1) (d.w_pos z)).le]
  field_simp [ne_of_gt (d.pp z),ne_of_gt (d.w_pos z),ne_of_gt (d.pa z.1)]
  <;> ring
end TorusLSVData
end
end LSV
