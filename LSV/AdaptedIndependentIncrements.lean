import LSV.FiniteHorizonBrownian
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Data.Finset.Max

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Independence of each increment from the past implies joint independence
of every finite ordered family of increments, in mathlib's standard sense. -/
theorem hasIndepIncrements_of_independent_past {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (W : ι → Ω → ℝ) (hW : StronglyAdapted ℱ W)
    (hind : ∀ s t,s≤t → Indep (ℱ s)
      (MeasurableSpace.comap (fun ω => W t ω-W s ω) (inferInstance : MeasurableSpace ℝ)) μ) :
    HasIndepIncrements W μ := by
  apply HasIndepIncrements.of_nat
  intro τ hτ _
  apply (iIndepFun_iff _ _ μ).mpr
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro f hf
    simp
  | @insert a S ha ih =>
    intro f hf
    have haS : a∉S := by intro hh; exact (ha a hh).false
    have hS (i) (hi : i∈S) := hf i (Finset.mem_insert_of_mem hi)
    have hA : MeasurableSet[ℱ (τ a)] (⋂ i∈S,f i) := by
      apply MeasurableSet.biInter (s := (S:Set ℕ)) S.countable_toSet
      intro i hi
      have hm : Measurable[ℱ (τ a)] (fun ω => W (τ (i+1)) ω-W (τ i) ω) :=
        ((hW (τ (i+1))).mono (ℱ.mono (hτ (Nat.succ_le_of_lt (ha i hi))))).measurable.sub
          ((hW (τ i)).mono (ℱ.mono (hτ (ha i hi).le))).measurable
      exact hm.comap_le _ (hS i hi)
    have he := (Indep_iff _ _ μ).mp (hind (τ a) (τ (a+1)) (hτ (Nat.le_succ a)))
      (⋂ i∈S,f i) (f a) hA (hf a (Finset.mem_insert_self a S))
    rw [Finset.set_biInter_insert,Finset.prod_insert haS]
    rw [inter_comm,he,ih hS,mul_comm]

/-- The finite-horizon Brownian predicate supplies the library's full joint
independent-increments property. -/
theorem FiniteHorizonBrownian.hasIndepIncrements {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} {hT : 0≤T} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W) :
    HasIndepIncrements W μ :=
  hasIndepIncrements_of_independent_past μ ℱ W hW.stronglyAdapted hW.increment_indep

end
end LSV
