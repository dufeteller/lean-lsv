import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.LatticeIntervals

/-! Finite reconstruction from increments. The ordered-time and cumulative-sum
construction follows the corresponding private helpers in mathlib's
`HasIndepIncrements/IsGaussianProcess.lean` (Etienne Marion, Apache 2.0).
Here it is exposed for non-Gaussian initial data and equality of path laws. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

def finiteTimesWithBottom {ι : Type*} [LinearOrder ι] [OrderBot ι]
    (I : Finset ι) : Fin (I.card+1) → ι :=
  Fin.cases ⊥ (I.orderEmbOfFin rfl)

theorem finiteTimesWithBottom_monotone {ι : Type*} [LinearOrder ι] [OrderBot ι]
    (I : Finset ι) : Monotone (finiteTimesWithBottom I) := by
  intro i j hij
  induction i using Fin.cases with
  | zero => exact bot_le
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (by simpa using hij)
    | succ j => exact (I.orderEmbOfFin rfl).monotone (by simpa using hij)

def finiteIncrementsToValues {ι : Type*} [LinearOrder ι]
    (I : Finset ι) : (Fin I.card → ℝ) →L[ℝ] (I → ℝ) :=
  { toFun x i := ∑ j ≤ (I.orderIsoOfFin rfl).symm i, x j
    map_add' x y := by ext; simp [Finset.sum_add_distrib]
    map_smul' m x := by ext; simp [Finset.mul_sum]
    cont := by fun_prop }

/-- Cumulative sums recover all selected process values when the process
starts at zero almost surely. The identity is simultaneous over the finite set. -/
theorem finiteIncrementsToValues_ae {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] [OrderBot ι] (μ : Measure Ω) (W : ι → Ω → ℝ)
    (hzero : W ⊥=ᵐ[μ](fun _ => 0)) (I : Finset ι) :
    (fun ω => I.restrict (W · ω))=ᵐ[μ]
      (finiteIncrementsToValues I) ∘
        (fun ω i => W (finiteTimesWithBottom I i.succ) ω-
          W (finiteTimesWithBottom I i.castSucc) ω) := by
  filter_upwards [hzero] with ω hω
  ext t
  simp only [Finset.restrict,finiteIncrementsToValues,ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply]
  rw [Fin.sum_Iic_sub _ (fun j => W (finiteTimesWithBottom I j) ω)]
  simp [finiteTimesWithBottom,hω,Finset.orderEmbOfFin]

end
end LSV
