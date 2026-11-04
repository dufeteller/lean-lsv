import LSV.ScalarCompactTestRecovery
import LSV.FourierKernelTestApproximation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Smooth physical-periodic lifts are uniformly dense among continuous
circle tests. This is proved by the already verified Fourier approximation. -/
theorem scalar_circle_smooth_dense (L : ℝ) (hL : 0<L)
    (h : C(UnitAddCircle,ℝ)) (ε : ℝ) (hε : 0<ε) :
    ∃ P : ScalarPeriodicKernel L, ∃ p : C(UnitAddCircle,ℝ),
      (∀ z, p z=P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))) ∧
      (∀ x, p ((x/L : ℝ) : UnitAddCircle)=P.value x) ∧
      (∀ z, |p z-h z|<ε) := by
  let F : ℝ × ℝ → ℝ := fun z => h ((z.2/L : ℝ) : UnitAddCircle)
  have hc : Continuous F := h.continuous.comp
    (continuous_quotient_mk'.comp (continuous_snd.div_const L))
  have hp : PeriodicXY F 1 L := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro x y
    dsimp [F]
    congr 1
    rw [add_div,div_self hL.ne']
    simp
  obtain ⟨c,hc⟩ := periodic_test_real_polynomial_dense 1 L zero_lt_one hL F hc hp ε hε
  let P : ScalarPeriodicKernel L := ⟨fun x => realFourierPolynomial 1 L c (0,x),
    (realFourierPolynomial_smooth 1 L c).comp (contDiff_const.prodMk contDiff_id),
    (realFourierPolynomial_periodic 1 L zero_lt_one hL c).2 0⟩
  let p : C(UnitAddCircle,ℝ) :=
    ⟨fun z => scalarCircleField L (fun tx => P.value tx.2) (fun _ => P.periodic) (0,z),
      (scalarCircleField_continuous L (fun tx => P.value tx.2)
        (P.smooth.continuous.comp continuous_snd) (fun _ => P.periodic)).comp
          (continuous_const.prodMk continuous_id)⟩
  have hrep (z : UnitAddCircle) : p z=P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)) :=
    scalarCircleField_rep L (fun tx => P.value tx.2) (fun _ => P.periodic) (0,z)
  refine ⟨P,p,hrep,fun x => scalarCircleField_coe L hL
    (fun tx => P.value tx.2) (fun _ => P.periodic) 0 x,?_⟩
  intro z
  rw [hrep]
  have hh := hc (0,L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))
  simpa only [F,P,mul_div_cancel_left₀ _ hL.ne',AddCircle.coe_equivIco] using hh

end
end LSV
