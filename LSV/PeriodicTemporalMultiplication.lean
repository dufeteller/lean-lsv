import LSV.PeriodicSpaceTimeTests

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def periodicTemporalMul {Lx Ly : ℝ} (φ : scalarCompactTests)
    (ψ : periodicSpaceTimeTests Lx Ly) : periodicSpaceTimeTests Lx Ly :=
  ⟨fun w => φ w.1*ψ w,⟨(φ.property.1.comp contDiff_fst).mul ψ.property.1,fun t =>
    ⟨fun y => ((ψ.property.2 t).1 y).smul (φ t),
     fun x => ((ψ.property.2 t).2 x).smul (φ t)⟩⟩⟩

theorem periodicTemporalMul_value {Lx Ly : ℝ} (φ : scalarCompactTests)
    (ψ : periodicSpaceTimeTests Lx Ly) (w : ℝ × (ℝ × ℝ)) :
    periodicTemporalMul φ ψ w=φ w.1*ψ w := rfl

theorem periodicTemporalMul_derivative_x {Lx Ly : ℝ} (φ : scalarCompactTests)
    (ψ : periodicSpaceTimeTests Lx Ly) (w : ℝ × (ℝ × ℝ)) :
    periodicTimeTestDerivative Lx Ly (1,0) (periodicTemporalMul φ ψ) w=
      φ w.1*periodicTimeTestDerivative Lx Ly (1,0) ψ w := by
  rcases w with ⟨t,z⟩
  have h1 := spatialTimeDerivative_x_slice _ (periodicTemporalMul φ ψ).property.1 t z
  have h2 := spatialTimeDerivative_x_slice _ ψ.property.1 t z
  change periodicTimeTestDerivative Lx Ly (1,0) (periodicTemporalMul φ ψ) (t,z)=_ at h1
  change periodicTimeTestDerivative Lx Ly (1,0) ψ (t,z)=_ at h2
  rw [h1,h2]
  exact (smooth_slice_derivative_x _ (periodicTimeTest_smooth_slice (periodicTemporalMul φ ψ) t) z.1 z.2).unique
    ((smooth_slice_derivative_x _ (periodicTimeTest_smooth_slice ψ t) z.1 z.2).const_mul (φ t))

theorem periodicTemporalMul_derivative_y {Lx Ly : ℝ} (φ : scalarCompactTests)
    (ψ : periodicSpaceTimeTests Lx Ly) (w : ℝ × (ℝ × ℝ)) :
    periodicTimeTestDerivative Lx Ly (0,1) (periodicTemporalMul φ ψ) w=
      φ w.1*periodicTimeTestDerivative Lx Ly (0,1) ψ w := by
  rcases w with ⟨t,z⟩
  have h1 := spatialTimeDerivative_y_slice _ (periodicTemporalMul φ ψ).property.1 t z
  have h2 := spatialTimeDerivative_y_slice _ ψ.property.1 t z
  change periodicTimeTestDerivative Lx Ly (0,1) (periodicTemporalMul φ ψ) (t,z)=_ at h1
  change periodicTimeTestDerivative Lx Ly (0,1) ψ (t,z)=_ at h2
  rw [h1,h2]
  exact (smooth_slice_derivative_y _ (periodicTimeTest_smooth_slice (periodicTemporalMul φ ψ) t) z.1 z.2).unique
    ((smooth_slice_derivative_y _ (periodicTimeTest_smooth_slice ψ t) z.1 z.2).const_mul (φ t))

theorem temporal_weight_active_bound (T Lx Ly : ℝ) (φ : scalarCompactTests) :
    ∃ C : ℝ, 0≤C ∧ ∀ᵐ w ∂activeRectMeasure T Lx Ly, |φ w.1|≤C :=
  continuous_active_rect_bound T Lx Ly (fun w => φ w.1) (φ.property.1.continuous.comp continuous_fst)
end
end LSV
