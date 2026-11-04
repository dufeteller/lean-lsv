import LSV.UniformConvolutionFiniteRank
import Mathlib.Analysis.Normed.Group.AddCircle

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A genuine real representative with least absolute value modulo L. -/
def wrappedCoordinate (L x : ℝ) : ℝ := x-(round (L⁻¹*x) : ℤ)*L

theorem wrappedCoordinate_abs (L x : ℝ) : |wrappedCoordinate L x|=‖(x : AddCircle L)‖ :=
  (AddCircle.norm_eq (p := L) (x := x)).symm

/-- Changing a translation to its actual short representative uses the
periodicity of the same spatial function in both coordinates. -/
theorem periodicXY_translation_wrapped (F : ℝ × ℝ → ℝ) (Lx Ly : ℝ)
    (hp : PeriodicXY F Lx Ly) (z h : ℝ × ℝ) :
    F (z.1+h.1,z.2+h.2)=F (z.1+wrappedCoordinate Lx h.1,z.2+wrappedCoordinate Ly h.2) := by
  have hx := (hp.1 (z.2+h.2)).sub_int_mul_eq (x := z.1+h.1) (round (Lx⁻¹*h.1))
  have hy := (hp.2 (z.1+wrappedCoordinate Lx h.1)).sub_int_mul_eq (x := z.2+h.2) (round (Ly⁻¹*h.2))
  have heX : z.1+h.1-(round (Lx⁻¹*h.1) : ℤ)*Lx=z.1+wrappedCoordinate Lx h.1 := by
    unfold wrappedCoordinate
    ring
  have heY : z.2+h.2-(round (Ly⁻¹*h.2) : ℤ)*Ly=z.2+wrappedCoordinate Ly h.2 := by
    unfold wrappedCoordinate
    ring
  rw [heX] at hx
  rw [heY] at hy
  exact hx.symm.trans hy.symm

/-- The gradient estimate is controlled by the physical torus distance,
including translations near the opposite sides of a fundamental period. -/
theorem TorusLSVData.spatial_translation_torus_bound (d : TorusLSVData) (h : ℝ × ℝ) :
    d.spatialTranslationL1 h ≤ (‖(h.1 : AddCircle d.Lx)‖+‖(h.2 : AddCircle d.Ly)‖)*d.gradientL1 := by
  let k := (wrappedCoordinate d.Lx h.1,wrappedCoordinate d.Ly h.2)
  have he : d.spatialTranslationL1 h=d.spatialTranslationL1 k := by
    unfold TorusLSVData.spatialTranslationL1
    congr 1
    funext x y
    rw [periodicXY_translation_wrapped d.p d.Lx d.Ly d.per_p (x,y) h]
  rw [he]
  have hb := d.spatial_translation_L1_bound k
  simpa only [k,wrappedCoordinate_abs] using hb

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem gridDensity_spatial_translation_torus_bound (s : g.FiniteFourierTrajectory m κ)
    (T B : ℝ) (hTime : (N:ℝ)*g.tau=T)
    (hF : (∑ i : Fin N, g.tau*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B)
    (h : ℝ × ℝ) :
    (∫ w, |s.gridSpatialDifference h w|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))^2 ≤
      2*T*B*(‖(h.1 : AddCircle g.initial.Lx)‖+‖(h.2 : AddCircle g.initial.Ly)‖)^2 := by
  let k := (wrappedCoordinate g.initial.Lx h.1,wrappedCoordinate g.initial.Ly h.2)
  have he (w : ℝ × (ℝ × ℝ)) : s.gridSpatialDifference h w=s.gridSpatialDifference k w := by
    unfold gridSpatialDifference
    rw [periodicXY_translation_wrapped (s.gridDensity w.1) g.initial.Lx g.initial.Ly
      (s.gridDensity_periodic_slice w.1) w.2 h]
  simp_rw [he]
  have hb := s.gridDensity_spatial_translation_bound T B hTime hF k
  simpa only [k,wrappedCoordinate_abs] using hb
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
