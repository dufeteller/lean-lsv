import LSV.LocalizedPredictableFiniteEnergy
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- First crossing of an energy level, capped at the terminal time. Empty
crossing sets have infimum equal to the terminal time in the complete order. -/
def energyLevelStop {Ω ι : Type*} [CompleteLinearOrder ι]
    (A : ι→Ω→ℝ) (R : ℝ) (ω : Ω) : ι := sInf {t | R≤A t ω}

theorem energyLevelStop_le_iff {Ω ι : Type*} [CompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι]
    (A : ι→Ω→ℝ) (hc : ∀ω,Continuous (A · ω)) (hm : ∀ω,Monotone (A · ω))
    (R : ℝ) (ω : Ω) (t : ι) :
    energyLevelStop A R ω≤t ↔ t=⊤ ∨ R≤A t ω := by
  classical
  by_cases hn : ({s | R≤A s ω} : Set ι).Nonempty
  · have hin : R≤A (energyLevelStop A R ω) ω :=
      IsClosed.sInf_mem hn (isClosed_le continuous_const (hc ω))
    constructor
    · intro ht
      exact Or.inr (hin.trans (hm ω ht))
    · rintro (rfl | ht)
      · exact le_top
      · exact sInf_le ht
  · have he : ({s | R≤A s ω} : Set ι)=∅:=Set.not_nonempty_iff_eq_empty.mp hn
    simp only [energyLevelStop,he,sInf_empty,top_le_iff]
    constructor
    · exact Or.inl
    · rintro (ht | ht)
      · exact ht
      · exact False.elim (hn ⟨t,ht⟩)

/-- Energy-level crossing times are stopping times without right-continuity
or completeness of the filtration. Continuity and monotonicity of the energy
paths supply the exact level-set identity. -/
theorem energyLevelStop_isStoppingTime {Ω ι : Type*} [MeasurableSpace Ω]
    [CompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (A : ι→Ω→ℝ) (ha : StronglyAdapted ℱ A)
    (hc : ∀ω,Continuous (A · ω)) (hm : ∀ω,Monotone (A · ω)) (R : ℝ) :
    IsStoppingTime ℱ (fun ω=>((energyLevelStop A R ω : ι) : WithTop ι)) := by
  intro t
  simp only [WithTop.coe_le_coe,energyLevelStop_le_iff A hc hm]
  by_cases ht:t=⊤
  · simp only [ht,true_or,Set.ofPred_true,MeasurableSet.univ]
  · simp only [ht,false_or]
    exact measurableSet_le measurable_const (ha t).measurable

/-- The energy cannot overshoot its localization level at the first crossing.
This uses continuity, not any regularity of the integrand generating the energy. -/
theorem energyLevelStop_value_le {Ω ι : Type*} [CompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι]
    (A : ι→Ω→ℝ) (hc : ∀ω,Continuous (A · ω)) (R : ℝ) (ω : Ω)
    (hzero : A ⊥ ω≤R) : A (energyLevelStop A R ω) ω≤R := by
  by_contra! h
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc (show (⊥:ι)≤energyLevelStop A R ω from bot_le)
    (hc ω).continuousOn (show R∈Icc (A ⊥ ω) (A (energyLevelStop A R ω) ω) from ⟨hzero,h.le⟩)
  have hstop : energyLevelStop A R ω≤t:=sInf_le (show R≤A t ω from he.ge)
  have heq:energyLevelStop A R ω=t:=le_antisymm hstop ht.2
  change A t ω=R at he
  rw [heq,he] at h
  exact lt_irrefl R h

theorem energyLevelStop_mono_level {Ω ι : Type*} [CompleteLinearOrder ι]
    (A : ι→Ω→ℝ) (ω : Ω) : Monotone (fun R=>energyLevelStop A R ω) := by
  intro R S hRS
  apply sInf_le_sInf
  intro t ht
  exact hRS.trans ht

/-- Once the threshold exceeds the total path energy, the capped stopping
time is exactly the terminal time. This is a pathwise exhaustion, not merely
convergence in probability. -/
theorem energyLevelStop_eq_top_of_total_lt {Ω ι : Type*} [CompleteLinearOrder ι]
    (A : ι→Ω→ℝ) (hm : ∀ω,Monotone (A · ω)) (R : ℝ) (ω : Ω)
    (hR : A ⊤ ω<R) : energyLevelStop A R ω=⊤ := by
  have he : ({t | R≤A t ω} : Set ι)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (not_le.mpr hR) (ht.trans (hm ω le_top))
  simp only [energyLevelStop,he,sInf_empty]

theorem energyLevelStop_exhausts {Ω ι : Type*} [CompleteLinearOrder ι]
    (A : ι→Ω→ℝ) (hm : ∀ω,Monotone (A · ω)) (ω : Ω) :
    ∃N:ℕ,∀n≥N,energyLevelStop A (n+1:ℝ) ω=⊤ := by
  obtain ⟨N,hN⟩:=exists_nat_gt (A ⊤ ω)
  refine ⟨N,fun n hn=>energyLevelStop_eq_top_of_total_lt A hm _ ω ?_⟩
  have hcast : (N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  linarith

end
end LSV
