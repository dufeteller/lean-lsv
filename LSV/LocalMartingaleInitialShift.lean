import LSV.LocalizedItoActualBracket
import Mathlib.Probability.Process.LocalProperty

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Adding an integrable initial random variable preserves local
martingales. The indicator at a zero localizing time is retained, so no
assumption that the new process starts at zero is needed. -/
theorem local_martingale_add_initial
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (X : ι → Ω → ℝ)
    (hX : ProbabilityTheory.Locally (fun Y => Martingale Y ℱ μ) ℱ X μ)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ ⊥] H) (hi : Integrable H μ) :
    ProbabilityTheory.Locally (fun Y => Martingale Y ℱ μ) ℱ
      (fun t u => X t u + H u) μ := by
  classical
  let τ := hX.localSeq
  refine ⟨τ, hX.isLocalizingSequence_localSeq, ?_⟩
  intro n
  let E : Set Ω := {u | ((⊥ : ι) : WithTop ι) < τ n u}
  have hE : MeasurableSet[ℱ ⊥] E := by
    simpa only [E, Set.compl_setOf, not_le] using
      (hX.isLocalizingSequence_localSeq.isStoppingTime n ⊥).compl
  have hC : Martingale (fun _ : ι => E.indicator H) ℱ μ :=
    martingale_const_fun ℱ μ (hH.indicator hE) (hi.indicator (ℱ.le ⊥ _ hE))
  convert (hX.stoppedProcess_localSeq n).add hC using 1
  funext t u
  change E.indicator (fun u => X ((min (↑t) (τ n u)).untopA) u + H u) u =
    E.indicator (X ((min (↑t) (τ n u)).untopA)) u + E.indicator H u
  by_cases hu : u ∈ E
  · simp only [Set.indicator_of_mem hu]
  · simp only [Set.indicator_of_notMem hu, zero_add]

end
end LSV
