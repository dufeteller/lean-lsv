import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Finite linear combinations of occupation coefficients retain their
L1 approximation errors under bounded measurable multipliers. -/
theorem finite_weighted_L1_error {α ι:Type*} [MeasurableSpace α] [Fintype ι]
    (μ:Measure α) (w f g:ι→α→ℝ)
    (hw:∀i,Measurable (w i)) (M:ι→ℝ) (hb:∀i x,‖w i x‖≤M i)
    (hfi:∀i,Integrable (f i) μ) (hgi:∀i,Integrable (g i) μ) :
    (∫x,|(∑i,w i x*f i x)-(∑i,w i x*g i x)| ∂μ)≤
      ∑i,M i*(∫x,|f i x-g i x| ∂μ) := by
  have hi (i) : Integrable (fun x=>w i x*(f i x-g i x)) μ :=
    ((hfi i).sub (hgi i)).bdd_mul (hw i).aestronglyMeasurable (ae_of_all _ (hb i))
  have he (x) : (∑i,w i x*f i x)-(∑i,w i x*g i x)=∑i,w i x*(f i x-g i x) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
  simp_rw [he]
  calc
    _ ≤ ∫x,(∑i,|w i x*(f i x-g i x)|) ∂μ :=
      integral_mono (integrable_finsetSum _ (fun i _=>hi i)).abs
        (integrable_finsetSum _ (fun i _=>(hi i).abs)) (fun x=>Finset.abs_sum_le_sum_abs _ _)
    _ = ∑i,∫x,|w i x*(f i x-g i x)| ∂μ :=
      integral_finsetSum _ (fun i _=>(hi i).abs)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∫x,M i*|f i x-g i x| ∂μ := by
          apply integral_mono (hi i).abs (((hfi i).sub (hgi i)).abs.const_mul (M i))
          intro x
          change |w i x*(f i x-g i x)|≤M i*|f i x-g i x|
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hb i x) (abs_nonneg _)
        _ = _ := integral_const_mul _ _

end
end LSV
