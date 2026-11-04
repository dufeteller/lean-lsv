import LSV.ClassicalScalarGridSources
import LSV.ClassicalScalarLaw

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarCurve

/-- Compatibility names for the fixed-torus nonlinear construction. These
are the actual constructed density and coefficients, not replacement data. -/
abbrev T (g : ClassicalPeriodicScalarCurve) := g.input.T
abbrev a (g : ClassicalPeriodicScalarCurve) := g.input.a
abbrev q (g : ClassicalPeriodicScalarCurve) := g.density.jet 0
abbrev qx (g : ClassicalPeriodicScalarCurve) := g.density.jet 1

theorem positive_T (g : ClassicalPeriodicScalarCurve) : 0<g.T := g.input.hT
theorem smooth_a (g : ClassicalPeriodicScalarCurve) : ContDiff ℝ ∞ g.a := g.input.smooth_a
theorem continuous_q (g : ClassicalPeriodicScalarCurve) : Continuous g.q := g.density.continuous 0
theorem continuous_qx (g : ClassicalPeriodicScalarCurve) : Continuous g.qx := g.density.continuous 1
theorem smooth_q_slice (g : ClassicalPeriodicScalarCurve) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => g.q (t,x)) := g.density.smooth_space 0 t
theorem q_slice_derivative (g : ClassicalPeriodicScalarCurve) (t x : ℝ) :
    HasDerivAt (fun y => g.q (t,y)) (g.qx (t,x)) x := g.density.spatial 0 t x

theorem positive_q (g : ClassicalPeriodicScalarCurve) (t : ℝ) (ht : t∈Icc 0 g.T) (x : ℝ) :
    0<g.q (t,x) := g.density.positive t ht x
theorem periodic_q (g : ClassicalPeriodicScalarCurve) (t : ℝ) :
    Function.Periodic (fun x => g.q (t,x)) g.initial.Lx := by
  rw [g.initialLx]; exact g.density.periodic 0 t
theorem mass_q (g : ClassicalPeriodicScalarCurve) (t : ℝ) (ht : t∈Icc 0 g.T) :
    (∫ x in Icc 0 g.initial.Lx, g.q (t,x))=1 := by
  rw [g.initialLx]; exact g.density.mass t ht

theorem positive_a (g : ClassicalPeriodicScalarCurve) (t x : ℝ) : 0<g.a (t,x) :=
  g.input.positive_a (t,x)
theorem periodic_a (g : ClassicalPeriodicScalarCurve) (t : ℝ) :
    Function.Periodic (fun x => g.a (t,x)) g.initial.Lx := by
  rw [g.initialLx]; exact g.input.periodic_a t

theorem initial_q_eq (g : ClassicalPeriodicScalarCurve) :
    (fun x => g.q (0,x))=g.initial.q := by
  funext x; change g.density.jet 0 (0,x)=g.initial.q x
  rw [g.density.initial,g.initial_q]

theorem initial_mass (g : ClassicalPeriodicScalarCurve) :
    rectIntegral g.initial.Lx g.initial.Ly (fun x y => g.initial.p (x,y))=1 := by
  change (∫ x in Icc 0 g.initial.Lx, g.initial.q x)=1
  rw [← g.initial_q_eq]; exact g.mass_q 0 ⟨le_rfl,g.positive_T.le⟩

-- The solver is exactly the already verified classical-grid solver.
abbrev finite_fourier_grid_from_scalar_curve := @finite_fourier_grid_exists

end ClassicalPeriodicScalarCurve
end
end LSV
