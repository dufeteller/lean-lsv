import LSV.FiniteEntropySpanBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

def realFourierPhase (Lx Ly : ℝ) (nx ny : ℤ) (w : ℝ × ℝ) : ℝ :=
  (2*Real.pi)*((nx : ℝ)*w.1/Lx+(ny : ℝ)*w.2/Ly)
def realFourierMode (Lx Ly : ℝ) (nx ny : ℤ) (sine : Bool) (w : ℝ × ℝ) : ℝ :=
  if sine then Real.sin (realFourierPhase Lx Ly nx ny w) else Real.cos (realFourierPhase Lx Ly nx ny w)

theorem realFourierPhase_smooth (Lx Ly : ℝ) (nx ny : ℤ) :
    ContDiff ℝ ∞ (realFourierPhase Lx Ly nx ny) := by
  unfold realFourierPhase
  fun_prop

theorem realFourierPhase_shift_x (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (nx ny : ℤ) (x y : ℝ) :
    realFourierPhase Lx Ly nx ny (x+Lx,y)=realFourierPhase Lx Ly nx ny (x,y)+(nx : ℝ)*(2*Real.pi) := by
  unfold realFourierPhase
  field_simp
  <;> ring

theorem realFourierPhase_shift_y (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (nx ny : ℤ) (x y : ℝ) :
    realFourierPhase Lx Ly nx ny (x,y+Ly)=realFourierPhase Lx Ly nx ny (x,y)+(ny : ℝ)*(2*Real.pi) := by
  unfold realFourierPhase
  field_simp
  <;> ring

theorem realFourier_sin_periodic (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) (nx ny : ℤ) :
    PeriodicXY (fun w => Real.sin (realFourierPhase Lx Ly nx ny w)) Lx Ly := by
  constructor
  · intro y x
    change Real.sin (realFourierPhase Lx Ly nx ny (x+Lx,y))=Real.sin (realFourierPhase Lx Ly nx ny (x,y))
    rw [realFourierPhase_shift_x Lx Ly hLx hLy]
    exact Real.sin_add_int_mul_two_pi _ nx
  · intro x y
    change Real.sin (realFourierPhase Lx Ly nx ny (x,y+Ly))=Real.sin (realFourierPhase Lx Ly nx ny (x,y))
    rw [realFourierPhase_shift_y Lx Ly hLx hLy]
    exact Real.sin_add_int_mul_two_pi _ ny

theorem realFourier_cos_periodic (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) (nx ny : ℤ) :
    PeriodicXY (fun w => Real.cos (realFourierPhase Lx Ly nx ny w)) Lx Ly := by
  constructor
  · intro y x
    change Real.cos (realFourierPhase Lx Ly nx ny (x+Lx,y))=Real.cos (realFourierPhase Lx Ly nx ny (x,y))
    rw [realFourierPhase_shift_x Lx Ly hLx hLy]
    exact Real.cos_add_int_mul_two_pi _ nx
  · intro x y
    change Real.cos (realFourierPhase Lx Ly nx ny (x,y+Ly))=Real.cos (realFourierPhase Lx Ly nx ny (x,y))
    rw [realFourierPhase_shift_y Lx Ly hLx hLy]
    exact Real.cos_add_int_mul_two_pi _ ny

theorem realFourierPhase_y_derivative (Lx Ly : ℝ) (nx ny : ℤ) (x y : ℝ) :
    HasDerivAt (fun t => realFourierPhase Lx Ly nx ny (x,t)) ((2*Real.pi)*(ny : ℝ)/Ly) y := by
  have hd := ((hasDerivAt_const y ((nx : ℝ)*x/Lx)).add
    (((hasDerivAt_id y).const_mul (ny : ℝ)).div_const Ly)).const_mul (2*Real.pi)
  change HasDerivAt (fun t => realFourierPhase Lx Ly nx ny (x,t))
    ((2*Real.pi)*(0+(ny : ℝ)*1/Ly)) y at hd
  convert hd using 1 <;> ring

/-- The nonzero y-frequency has zero actual Lebesgue mean on one period,
by a periodic primitive, not by an assumed Fourier orthogonality formula. -/
theorem realFourierMode_mean_zero (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (nx ny : ℤ) (hny : ny ≠ 0) (sine : Bool) (x : ℝ) :
    marginal Ly (realFourierMode Lx Ly nx ny sine) x=0 := by
  let omega := (2*Real.pi)*(ny : ℝ)/Ly
  have homega : omega ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) (by exact_mod_cast hny)) (ne_of_gt hLy)
  have hsin : Continuous (fun y => Real.sin (realFourierPhase Lx Ly nx ny (x,y))) :=
    ((realFourierPhase_smooth Lx Ly nx ny).sin.continuous.comp (continuous_const.prodMk continuous_id))
  have hcos : Continuous (fun y => Real.cos (realFourierPhase Lx Ly nx ny (x,y))) :=
    ((realFourierPhase_smooth Lx Ly nx ny).cos.continuous.comp (continuous_const.prodMk continuous_id))
  cases sine with
  | false =>
    have hi := integral_periodic_derivative
      (fun y => Real.sin (realFourierPhase Lx Ly nx ny (x,y)))
      (fun y => omega*Real.cos (realFourierPhase Lx Ly nx ny (x,y))) Ly 0
      ((realFourier_sin_periodic Lx Ly hLx hLy nx ny).2 x)
      (fun y => by convert (realFourierPhase_y_derivative Lx Ly nx ny x y).sin using 1 <;> try dsimp [omega] <;> ring)
      (hcos.const_mul omega)
    rw [intervalIntegral.integral_const_mul] at hi
    have hz := (mul_eq_zero.mp hi).resolve_left homega
    simpa only [realFourierMode,Bool.false_eq_true,ite_false,marginal,zero_add,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hLy.le] using hz
  | true =>
    have hi := integral_periodic_derivative
      (fun y => Real.cos (realFourierPhase Lx Ly nx ny (x,y)))
      (fun y => (-omega)*Real.sin (realFourierPhase Lx Ly nx ny (x,y))) Ly 0
      ((realFourier_cos_periodic Lx Ly hLx hLy nx ny).2 x)
      (fun y => by convert (realFourierPhase_y_derivative Lx Ly nx ny x y).cos using 1 <;> try dsimp [omega] <;> ring)
      (hsin.const_mul (-omega))
    rw [intervalIntegral.integral_const_mul] at hi
    have hz := (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr homega)
    simpa only [realFourierMode,ite_true,marginal,zero_add,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hLy.le] using hz

theorem realFourierMode_profile (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (nx ny : ℤ) (hny : ny ≠ 0) (sine : Bool) :
    realFourierMode Lx Ly nx ny sine ∈ periodicEntropySubmodule Lx Ly := by
  refine ⟨?_,?_,realFourierMode_mean_zero Lx Ly hLx hLy nx ny hny sine⟩
  · cases sine with
    | false => exact (realFourierPhase_smooth Lx Ly nx ny).cos
    | true => exact (realFourierPhase_smooth Lx Ly nx ny).sin
  · cases sine with
    | false => exact realFourier_cos_periodic Lx Ly hLx hLy nx ny
    | true => exact realFourier_sin_periodic Lx Ly hLx hLy nx ny

abbrev RealFourierIndex (m : ℕ) := Fin (2*m+1) × Fin m × Bool

def realFourierGenerators (Lx Ly : ℝ) (m : ℕ) (i : RealFourierIndex m) : ℝ × ℝ → ℝ :=
  realFourierMode Lx Ly ((i.1.val : ℤ)-(m : ℤ)) ((i.2.1.val : ℤ)+1) i.2.2

theorem realFourierGenerators_profile (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (m : ℕ) (i : RealFourierIndex m) :
    realFourierGenerators Lx Ly m i ∈ periodicEntropySubmodule Lx Ly := by
  apply realFourierMode_profile Lx Ly hLx hLy
  have hn : 0 ≤ (i.2.1.val : ℤ) := Int.natCast_nonneg _
  omega

namespace PeriodicLSVCoefficients

/-- A finite FOURIER step exists. Smoothness, periodicity, zero factor mean
and independence are now all discharged by concrete generators and a basis
of their actual span; no Fourier independence premise is supplied. -/
theorem finite_fourier_periodic_step_exists (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ κ ρstar : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1) (m : ℕ) :
    ∃ c : Fin (Module.finrank ℝ (finiteEntropySpan (realFourierGenerators d.Lx d.Ly m))) → ℝ,
      d.penalizedFiniteResidual q dOld.p τ κ
        (finiteEntropySpanBasisFunctions (realFourierGenerators d.Lx d.Ly m)) c=0 := by
  exact d.finite_periodic_step_from_generators dOld hLx hLy q τ κ ρstar hτ hκ hq hpq hpqper hscalar
    hρ hρstar (realFourierGenerators d.Lx d.Ly m) (realFourierGenerators_profile d.Lx d.Ly d.hLx d.hLy m)
end PeriodicLSVCoefficients
end
end LSV
