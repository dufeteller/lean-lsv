import LSV.AdaptedIndependentIncrements
import Mathlib.Probability.Independence.Process.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An adapted finite sequence is independent if each variable after the
first is independent of the sigma-algebra containing all preceding ones. -/
theorem iIndepFun_of_successive_independent_past {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (n : ℕ) (τ : Fin (n+1) → ι) (hτ : Monotone τ)
    (X : Fin (n+1) → Ω → ℝ) (hX : ∀ i,Measurable[ℱ (τ i)] (X i))
    (hind : ∀ i : Fin n,Indep (ℱ (τ i.castSucc))
      (MeasurableSpace.comap (X i.succ) (inferInstance : MeasurableSpace ℝ)) μ) :
    iIndepFun X μ := by
  apply (iIndepFun_iff _ _ μ).mpr
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro f hf; simp
  | @insert a S ha ih =>
    intro f hf
    have haS : a∉S := by intro hh; exact (ha a hh).false
    have hS (i) (hi : i∈S) := hf i (Finset.mem_insert_of_mem hi)
    obtain rfl | ha0 := eq_or_ne a 0
    · have hSE : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun i hi => (not_lt_of_ge (Fin.zero_le i)) (ha i hi))
      simp [hSE]
    · let j : Fin n := a.pred ha0
      have hja : j.succ=a := Fin.succ_pred a ha0
      have hA : MeasurableSet[ℱ (τ j.castSucc)] (⋂ i∈S,f i) := by
        apply MeasurableSet.biInter (s := (S:Set (Fin (n+1)))) S.countable_toSet
        intro i hi
        have hij : i≤j.castSucc := by
          have hh := ha i hi
          rw [← hja] at hh
          exact Fin.le_castSucc_iff.mpr hh
        exact ((hX i).mono (ℱ.mono (hτ hij)) le_rfl).comap_le _ (hS i hi)
      have he := (Indep_iff _ _ μ).mp (hind j)
        (⋂ i∈S,f i) (f a) hA (by rw [hja]; exact hf a (Finset.mem_insert_self a S))
      rw [Finset.set_biInter_insert,Finset.prod_insert haS]
      rw [inter_comm,he,ih hS,mul_comm]

/-- Initial data measurable at time zero and a finite ordered collection
of Brownian increments are jointly independent. No initial moment is used. -/
theorem FiniteHorizonBrownian.initial_iIndepIncrements {Ω : Type*}
    [MeasurableSpace Ω] {T : ℝ} {hT : 0≤T}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (n : ℕ) (τ : Fin (n+1) → Icc (0:ℝ) T) (hτ : Monotone τ) :
    iIndepFun (Fin.cases (motive := fun _ => Ω → ℝ) ξ (fun i : Fin n =>
      fun ω => W (τ i.succ) ω-W (τ i.castSucc) ω)) μ := by
  apply iIndepFun_of_successive_independent_past μ ℱ n τ hτ
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hξ.mono (ℱ.mono (τ 0).2.1) le_rfl
    · exact (hW.stronglyAdapted (τ j.succ)).measurable.sub
        (((hW.stronglyAdapted (τ j.castSucc)).mono
          (ℱ.mono (hτ (Fin.castSucc_le_succ j)))).measurable)
  · intro i
    exact hW.increment_indep _ _ (hτ (Fin.castSucc_le_succ i))

/-- The initial variable is independent of the entire finite increment
vector, not only of each increment separately. -/
theorem FiniteHorizonBrownian.indep_initial_increments {Ω : Type*}
    [MeasurableSpace Ω] {T : ℝ} {hT : 0≤T}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (n : ℕ) (τ : Fin (n+1) → Icc (0:ℝ) T) (hτ : Monotone τ) :
    IndepFun ξ (fun ω (i : Fin n) => W (τ i.succ) ω-W (τ i.castSucc) ω) μ := by
  classical
  let X : Fin (n+1) → Ω → ℝ := Fin.cases ξ
    (fun i : Fin n => fun ω => W (τ i.succ) ω-W (τ i.castSucc) ω)
  have hX : ∀ i,Measurable (X i) := by
    intro i
    refine Fin.cases (hξ.mono (ℱ.le _) le_rfl) (fun j => ?_) i
    exact ((hW.stronglyAdapted _).mono (ℱ.le _)).measurable.sub
      ((hW.stronglyAdapted _).mono (ℱ.le _)).measurable
  let S : Finset (Fin (n+1)) := {0}
  let U : Finset (Fin (n+1)) := Finset.univ.erase 0
  have hi := (hW.initial_iIndepIncrements ξ hξ n τ hτ).indepFun_finset S U
    (by simp [S,U]) hX
  have hh := hi.comp (_mγ := (inferInstance : MeasurableSpace ℝ))
    (_mγ' := (inferInstance : MeasurableSpace (Fin n → ℝ)))
    (φ := fun u : S → ℝ => u ⟨0,by simp [S]⟩)
    (ψ := fun u : U → ℝ => fun i : Fin n => u ⟨i.succ,by simp [U]⟩)
    (measurable_pi_apply _) (Measurable.of_eval (fun i => measurable_pi_apply _))
  simpa [X,Function.comp_def] using hh

end
end LSV
