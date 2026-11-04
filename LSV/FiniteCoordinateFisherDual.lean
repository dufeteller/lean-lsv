import LSV.PeriodicSpaceTimeTests

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def coordinateVector (i : Fin 2) : ℝ × ℝ := if i=0 then (1,0) else (0,1)
def coordinateDerivative (i : Fin 2) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  if i=0 then partialX F else partialY F

theorem coordinateDerivative_continuous (i : Fin 2) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    Continuous (coordinateDerivative i F) := by
  by_cases hi : i=0 <;> simp only [coordinateDerivative,hi,if_true,if_false]
  · exact (smooth_partialX _ hF).continuous
  · exact (smooth_partialY _ hF).continuous

theorem periodicTimeTest_coordinate_slice {Lx Ly : ℝ} (φ : periodicSpaceTimeTests Lx Ly)
    (i : Fin 2) (t : ℝ) (z : ℝ × ℝ) :
    periodicTimeTestDerivative Lx Ly (coordinateVector i) φ (t,z)=
      coordinateDerivative i (fun z => φ (t,z)) z := by
  by_cases hi : i=0
  · change spatialTimeDerivative (φ : ℝ × (ℝ × ℝ) → ℝ) (coordinateVector i) (t,z)=_
    simpa only [coordinateVector,coordinateDerivative,hi,if_true] using
      spatialTimeDerivative_x_slice (φ : ℝ × (ℝ × ℝ) → ℝ) φ.property.1 t z
  · change spatialTimeDerivative (φ : ℝ × (ℝ × ℝ) → ℝ) (coordinateVector i) (t,z)=_
    simpa only [coordinateVector,coordinateDerivative,hi,if_false] using
      spatialTimeDerivative_y_slice (φ : ℝ × (ℝ × ℝ) → ℝ) φ.property.1 t z

theorem fisher_dual_pointwise (p D u : ℝ) (hp : 0<p) : 2*D*u-p*u^2≤D^2/p := by
  apply (le_div_iff₀ hp).mpr
  nlinarith [sq_nonneg (D-p*u)]

namespace TorusLSVData

def coordinateFisher (d : TorusLSVData) (i : Fin 2) : ℝ :=
  if i=0 then d.priceFisher else d.factorFisher

theorem coordinateFisher_product_integral (d : TorusLSVData) (i : Fin 2) :
    d.coordinateFisher i = ∫ z, (coordinateDerivative i d.p z)^2/d.p z
      ∂rectangleMeasure d.Lx d.Ly := by
  by_cases hi : i=0
  · simpa only [coordinateFisher,coordinateDerivative,hi,if_true,priceFisher,rectangleMeasure] using
      rectIntegral_eq_product_integral d.Lx d.Ly (fun z => (partialX d.p z)^2/d.p z)
        (((smooth_partialX _ d.sp).continuous.pow 2).div d.sp.continuous (fun z => ne_of_gt (d.pp z)))
  · simpa only [coordinateFisher,coordinateDerivative,hi,if_false,factorFisher,rectangleMeasure] using
      rectIntegral_eq_product_integral d.Lx d.Ly (fun z => (partialY d.p z)^2/d.p z)
        (((smooth_partialY _ d.sp).continuous.pow 2).div d.sp.continuous (fun z => ne_of_gt (d.pp z)))

theorem coordinateFisher_nonnegative (d : TorusLSVData) (i : Fin 2) : 0≤d.coordinateFisher i := by
  rw [d.coordinateFisher_product_integral]
  exact integral_nonneg (fun z => div_nonneg (sq_nonneg _) (d.pp z).le)

/-- A true finite smooth-density dual bound from periodic integration by
parts and completion of the square; no distributional formula is assumed. -/
theorem coordinateFisher_dual_bound (d : TorusLSVData) (i : Fin 2)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpψ : PeriodicXY ψ d.Lx d.Ly) :
    -2*(∫ z, d.p z*coordinateDerivative i ψ z ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, d.p z*(ψ z)^2 ∂rectangleMeasure d.Lx d.Ly) ≤ d.coordinateFisher i := by
  have hD := coordinateDerivative_continuous i d.p d.sp
  have hψD := coordinateDerivative_continuous i ψ hψ
  have hIBP : rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*coordinateDerivative i ψ (x,y)) =
      -rectIntegral d.Lx d.Ly (fun x y => coordinateDerivative i d.p (x,y)*ψ (x,y)) := by
    by_cases hi : i=0
    · simpa only [coordinateDerivative,hi,if_true] using
        smooth_rect_ibp_x d.Lx d.Ly d.hLx d.p ψ d.sp hψ d.per_p hpψ
    · simpa only [coordinateDerivative,hi,if_false] using
        smooth_rect_ibp_y d.Lx d.Ly d.hLy d.p ψ d.sp hψ d.per_p hpψ
  rw [rectIntegral_eq_product_integral d.Lx d.Ly (fun z => d.p z*coordinateDerivative i ψ z) (d.sp.continuous.mul hψD),
    rectIntegral_eq_product_integral d.Lx d.Ly (fun z => coordinateDerivative i d.p z*ψ z) (hD.mul hψ.continuous)] at hIBP
  have h1 : Integrable (fun z => 2*(coordinateDerivative i d.p z*ψ z)) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable d.Lx d.Ly (fun x y => 2*(coordinateDerivative i d.p (x,y)*ψ (x,y))) (continuous_const.mul (hD.mul hψ.continuous))
  have h2 : Integrable (fun z => d.p z*(ψ z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable d.Lx d.Ly (fun x y => d.p (x,y)*(ψ (x,y))^2) (d.sp.continuous.mul (hψ.continuous.pow 2))
  have h3 : Integrable (fun z => (coordinateDerivative i d.p z)^2/d.p z) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable d.Lx d.Ly (fun x y => (coordinateDerivative i d.p (x,y))^2/d.p (x,y)) ((hD.pow 2).div d.sp.continuous (fun z => ne_of_gt (d.pp z)))
  have hb := integral_mono (h1.sub h2) h3 (fun z => by
    have hh := fisher_dual_pointwise (d.p z) (coordinateDerivative i d.p z) (ψ z) (d.pp z)
    change 2*(coordinateDerivative i d.p z*ψ z)-d.p z*(ψ z)^2≤_
    nlinarith [hh])
  simp only [Pi.sub_apply] at hb
  erw [integral_sub h1 h2,integral_const_mul,← d.coordinateFisher_product_integral i] at hb
  change (∫ z, d.p z*coordinateDerivative i ψ z ∂rectangleMeasure d.Lx d.Ly)=
    -(∫ z, coordinateDerivative i d.p z*ψ z ∂rectangleMeasure d.Lx d.Ly) at hIBP
  linarith
end TorusLSVData
end
end LSV
