import LSV.WeakTorusCoordinateSwap
import LSV.Classical.ActualWeakFactorRoot

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- A raw price derivative of the same limiting density is constructed
before any conditional quotient is differentiated. This fixed-torus result
uses the finite Fisher budget S.B; it makes no uniform expanding-torus claim. -/
theorem actual_raw_price_derivative_and_roots (L : S.StrongDensityLimit) :
    ∃ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0) ∧
      (∀ w,L.density w=0 → D w=0) ∧
      Integrable (fun w => (D w)^2/L.density w)
        (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∀ rExp : ℝ,1<rExp → rExp<2 →
        MemLp (fun w => rootGradient (1/rExp) (L.density w) (D w))
          (ENNReal.ofReal rExp) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
        HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
          (fun w => (L.density w)^(1/rExp))
          (fun w => rootGradient (1/rExp) (L.density w) (D w)) (1,0)) := by
  obtain ⟨D,hw,hE,hz,_,_⟩ := S.actual_density_spatial_weak_derivative L 0
  have hwp : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0) := hw
  refine ⟨D,hwp,hz,hE,?_⟩
  intro rExp hr hr2
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  have hz' := ae_of_all (activeRectMeasure g.T g.initial.Lx g.initial.Ly) hz
  have hb := weighted_rootGradient_integral_estimate L.density D (fun _ => 1) rExp hr hr2 hp0
    (ae_of_all _ (fun _ => by norm_num)) hz'
    (by simpa only [one_mul] using hE)
    (by simpa only [Real.one_rpow,mul_one] using hwp.1)
  have hm : AEStronglyMeasurable (fun w => rootGradient (1/rExp) (L.density w) (D w))
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    ((hwp.1.aemeasurable.pow_const (1/rExp-1)).aestronglyMeasurable.const_mul (1/rExp)).mul
      hwp.2.1.aestronglyMeasurable
  have hα := root_exponent_parameters rExp hr hr2
  exact ⟨memLp_of_integrable_abs_rpow _ rExp (by linarith) hm hb.1,
    periodic_price_root_chain g.T g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy
      L.density D (1/rExp) hwp hp0 hz' hα.1 hα.2.1
      (integrable_of_abs_rpow _ rExp hr.le hm hb.1)⟩

end ClassicalSelectedFiniteDensitySequence
end
end LSV
