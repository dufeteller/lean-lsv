import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped BigOperators
set_option autoImplicit false
namespace LSV

/-- Finite, bounded, measurable scalar multipliers act on real L1 fields.
The integrability of every product and of their sum is derived. -/
theorem finite_weighted_L1_bound {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (c u : I→X→ℝ) (hc : ∀i,Measurable (c i))
    (hu : ∀i,Integrable (u i) μ) (K : ℝ) (hK : ∀i,∀x,|c i x|≤K) :
    Integrable (fun x=>∑i,c i x*u i x) μ ∧
      (∫x,|∑i,c i x*u i x| ∂μ)≤K*∑i,∫x,|u i x| ∂μ := by
  have hi (i) : Integrable (fun x=>c i x*u i x) μ :=
    (hu i).bdd_mul (hc i).aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hK i x))
  have hs:=integrable_finsetSum Finset.univ (fun i _=>hi i)
  refine ⟨hs,?_⟩
  calc
    _≤∫x,(∑i,|c i x*u i x|) ∂μ :=
      integral_mono hs.abs (integrable_finsetSum _ (fun i _=>(hi i).abs))
        (fun x=>Finset.abs_sum_le_sum_abs _ _)
    _=∑i,∫x,|c i x*u i x| ∂μ :=integral_finsetSum _ (fun i _=>(hi i).abs)
    _≤∑i,K*(∫x,|u i x| ∂μ) :=by
      apply Finset.sum_le_sum
      intro i _
      rw [←integral_const_mul]
      apply integral_mono (hi i).abs ((hu i).abs.const_mul K)
      intro x
      change |c i x*u i x|≤K*|u i x|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hK i x) (abs_nonneg _)
    _=_:=by rw [Finset.mul_sum]

end LSV
