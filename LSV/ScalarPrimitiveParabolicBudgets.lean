import LSV.ScalarWeakConstruction
import LSV.ScalarAveragedDerivatives

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- Fixed-cylinder ellipticity, boundedness and spatial Lipschitzness follow
from the primitive smooth periodic coefficient. They are not extra premises
on the constructed scalar solution, nor uniform bounds in an external index. -/
theorem parabolic_coefficient_budgets (d : SmoothPeriodicScalarInput) :
    ∃ m A : ℝ, ∃ B : NNReal, 0<m ∧ 0≤A ∧
      (∀ t∈Icc 0 d.T, ∀ x, m≤d.a (t,x) ∧ |d.a (t,x)|≤A) ∧
      ∀ t∈Icc 0 d.T, LipschitzWith B (fun x => d.a (t,x)) := by
  obtain ⟨m,A,hm,hA,ha⟩ := positive_periodic_cylinder_bounds d.T d.L d.hL d.a
    d.smooth_a.continuous (fun _ _ _ => d.positive_a _) d.periodic_a
  have hD := (smooth_partialY d.a d.smooth_a).continuous
  have hper := partialY_spatial_periodic d.a d.smooth_a d.L d.periodic_a
  have hp : ∀ t, Function.Periodic (fun x => 1+|partialY d.a (t,x)|) d.L := by
    intro t x
    dsimp only
    rw [show partialY d.a (t,x+d.L)=partialY d.a (t,x) from hper t x]
  obtain ⟨_,D,_,hDp,hDb⟩ := positive_periodic_cylinder_bounds d.T d.L d.hL
    (fun tx => 1+|partialY d.a tx|) (continuous_const.add hD.abs)
    (fun t _ x => by positivity) hp
  refine ⟨m,A,⟨D,hDp.le⟩,hm,hA.le,?_,?_⟩
  · intro t ht x
    rw [abs_of_pos (d.positive_a (t,x))]
    exact ha t ht x
  · intro t ht
    apply lipschitzWith_of_nnnorm_deriv_le
      ((d.smooth_a.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun y => d.a (t,y)) x‖≤D
    rw [(smooth_slice_derivative_y d.a d.smooth_a t x).deriv,Real.norm_eq_abs]
    linarith [(hDb t ht x).2]

end SmoothPeriodicScalarInput
end
end LSV
