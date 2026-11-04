import LSV.InitialIndependentIncrements
import LSV.FiniteIncrementReconstruction
import Mathlib.Probability.Process.FiniteDimensionalLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {T : ℝ} {hT : 0≤T} {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {𝒢 : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω')}
  {W : Icc (0:ℝ) T → Ω → ℝ} {V : Icc (0:ℝ) T → Ω' → ℝ}

/-- Ordered Brownian increment vectors have the same law on different
probability spaces. This follows from their joint independence and Gaussian laws. -/
theorem FiniteHorizonBrownian.increments_identDistrib
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (n : ℕ) (τ : Fin (n+1) → Icc (0:ℝ) T) (hτ : Monotone τ) :
    IdentDistrib (fun ω (i : Fin n) => W (τ i.succ) ω-W (τ i.castSucc) ω)
      (fun ω (i : Fin n) => V (τ i.succ) ω-V (τ i.castSucc) ω) μ ν := by
  have hmW (i : Fin n) := (hW.increment_law _ _ (hτ (Fin.castSucc_le_succ i))).aemeasurable
  have hmV (i : Fin n) := (hV.increment_law _ _ (hτ (Fin.castSucc_le_succ i))).aemeasurable
  refine ⟨.of_eval hmW,.of_eval hmV,?_⟩
  rw [iIndepFun.map_fun_eq_pi_map hmW (hW.hasIndepIncrements n τ hτ),
    iIndepFun.map_fun_eq_pi_map hmV (hV.hasIndepIncrements n τ hτ)]
  congr 1
  funext i
  rw [(hW.increment_law _ _ (hτ (Fin.castSucc_le_succ i))).map_eq,
    (hV.increment_law _ _ (hτ (Fin.castSucc_le_succ i))).map_eq]

/-- Every finite-dimensional law of a finite-horizon Brownian motion is
uniquely determined, without any assumption on the underlying space. -/
theorem FiniteHorizonBrownian.finite_identDistrib
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (I : Finset (Icc (0:ℝ) T)) :
    IdentDistrib (fun ω => I.restrict (W · ω))
      (fun ω => I.restrict (V · ω)) μ ν := by
  letI : Fact (0≤T) := ⟨hT⟩
  have heW := finiteIncrementsToValues_ae μ W hW.zero_ae I
  have heV := finiteIncrementsToValues_ae ν V hV.zero_ae I
  have hmW : Measurable (fun ω => I.restrict (W · ω)) :=
    Measurable.of_eval (fun i => ((hW.stronglyAdapted _).mono (ℱ.le _)).measurable)
  have hmV : Measurable (fun ω => I.restrict (V · ω)) :=
    Measurable.of_eval (fun i => ((hV.stronglyAdapted _).mono (𝒢.le _)).measurable)
  have hi := (hW.increments_identDistrib hV I.card (finiteTimesWithBottom I)
    (finiteTimesWithBottom_monotone I)).comp (finiteIncrementsToValues I).measurable
  exact (IdentDistrib.of_ae_eq hmW.aemeasurable heW).trans
    (hi.trans (IdentDistrib.of_ae_eq hmV.aemeasurable heV).symm)

/-- The initial variable is independent of every finite vector of Brownian
values, including time zero, where the Brownian is almost surely zero. -/
theorem FiniteHorizonBrownian.indep_initial_finite
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (I : Finset (Icc (0:ℝ) T)) :
    IndepFun ξ (fun ω => I.restrict (W · ω)) μ := by
  letI : Fact (0≤T) := ⟨hT⟩
  have hi := hW.indep_initial_increments ξ hξ I.card (finiteTimesWithBottom I)
    (finiteTimesWithBottom_monotone I)
  have hc := hi.comp (_mγ := (inferInstance : MeasurableSpace ℝ))
    (_mγ' := (inferInstance : MeasurableSpace (I → ℝ)))
    measurable_id (finiteIncrementsToValues I).measurable
  exact hc.congr (Filter.EventuallyEq.rfl)
    (finiteIncrementsToValues_ae μ W hW.zero_ae I).symm

/-- Independence from time-zero data holds for the entire coordinate
process, derived from finite-dimensional independence. -/
theorem FiniteHorizonBrownian.indep_initial_process
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ) :
    IndepFun ξ (fun ω t => W t ω) μ :=
  IndepFun.indepFun_process (hξ.mono (ℱ.le _) le_rfl)
    (fun t => ((hW.stronglyAdapted t).mono (ℱ.le t)).measurable)
    (hW.indep_initial_finite ξ hξ)

/-- Brownian coordinate processes on different spaces have identical laws. -/
theorem FiniteHorizonBrownian.process_identDistrib
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V) :
    IdentDistrib (fun ω t => W t ω) (fun ω t => V t ω) μ ν := by
  have hmW : Measurable (fun ω t => W t ω) :=
    Measurable.of_eval (fun t => ((hW.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have hmV : Measurable (fun ω t => V t ω) :=
    Measurable.of_eval (fun t => ((hV.stronglyAdapted t).mono (𝒢.le t)).measurable)
  refine ⟨hmW.aemeasurable,hmV.aemeasurable,?_⟩
  have hpW := isProjectiveLimit_map (P:=μ) hmW.aemeasurable
  have he (I : Finset (Icc (0:ℝ) T)) := (hW.finite_identDistrib hV I).map_eq
  simp_rw [he] at hpW
  exact hpW.unique (isProjectiveLimit_map hmV.aemeasurable)

end
end LSV
