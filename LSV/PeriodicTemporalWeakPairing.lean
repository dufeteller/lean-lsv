import LSV.PeriodicTemporalMultiplication

open MeasureTheory
set_option autoImplicit false
namespace LSV
noncomputable section

theorem periodic_temporal_weak_pairing_x {T Lx Ly : ℝ}
    {p D : ℝ × (ℝ × ℝ) → ℝ}
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (1,0))
    (φ : scalarCompactTests) (ψ : periodicSpaceTimeTests Lx Ly) :
    (∫ w, φ w.1*(D w*ψ w) ∂activeRectMeasure T Lx Ly)=
      -(∫ w, φ w.1*(p w*periodicTimeTestDerivative Lx Ly (1,0) ψ w) ∂activeRectMeasure T Lx Ly) := by
  have hh := hw.2.2 (periodicTemporalMul φ ψ)
  simp_rw [periodicTemporalMul_value,periodicTemporalMul_derivative_x] at hh
  have he (a b : ℝ × (ℝ × ℝ) → ℝ) : (fun w => a w*(φ w.1*b w))=(fun w => φ w.1*(a w*b w)) := by funext w; ring
  simpa only [he] using hh

theorem periodic_temporal_weak_pairing_y {T Lx Ly : ℝ}
    {p D : ℝ × (ℝ × ℝ) → ℝ}
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1))
    (φ : scalarCompactTests) (ψ : periodicSpaceTimeTests Lx Ly) :
    (∫ w, φ w.1*(D w*ψ w) ∂activeRectMeasure T Lx Ly)=
      -(∫ w, φ w.1*(p w*periodicTimeTestDerivative Lx Ly (0,1) ψ w) ∂activeRectMeasure T Lx Ly) := by
  have hh := hw.2.2 (periodicTemporalMul φ ψ)
  simp_rw [periodicTemporalMul_value,periodicTemporalMul_derivative_y] at hh
  have he (a b : ℝ × (ℝ × ℝ) → ℝ) : (fun w => a w*(φ w.1*b w))=(fun w => φ w.1*(a w*b w)) := by funext w; ring
  simpa only [he] using hh
end
end LSV
