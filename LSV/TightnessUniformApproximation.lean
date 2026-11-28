import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Intersecting shrinking closed neighborhoods of compact approximants
gives a compact set, also in infinite-dimensional complete metric spaces. -/
theorem isCompact_iInter_cthickening_of_tendsto_zero
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    (K : ℕ→Set E) (hK : ∀n, IsCompact (K n))
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    IsCompact (⋂n, Metric.cthickening (r n) (K n)) := by
  have ht : TotallyBounded (⋂n, Metric.cthickening (r n) (K n)) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (hr.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))).exists
    obtain ⟨S,hS,hcover⟩ := Metric.totallyBounded_iff.mp (hK n).totallyBounded (ε/2) (by positivity)
    refine ⟨S,hS,?_⟩
    intro x hx
    have hx' := Metric.cthickening_subset_iUnion_closedBall_of_lt (K n)
      (show 0<ε/2 by positivity) hn (mem_iInter.mp hx n)
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx'
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcover hy)
    apply mem_iUnion₂.mpr
    refine ⟨z,hz,?_⟩
    have hdist := dist_triangle x y z
    have hh : dist x y≤ε/2 := hxy
    have hh' : dist y z<ε/2 := hyz
    change dist x z<ε
    linarith
  exact ht.isCompact_of_isClosed (isClosed_iInter (fun _=>Metric.isClosed_cthickening))

/-- Uniform approximation in probability by tight families transfers
tightness. Approximation means small distance, not equality outside an
exceptional event; the target metric space must be complete. -/
theorem isTight_of_uniform_approximation_in_probability
    {ι Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ι→ProbabilityMeasure Ω) (X : ι→Ω→E) (hX : ∀i, Measurable (X i))
    (happrox : ∀ r δ : ℝ, 0<r → 0<δ →
      ∃ Y : ι→Ω→E, (∀i, Measurable (Y i)) ∧
        IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (Y i))) ∧
        ∀i, (P i:Measure Ω) {ω | r<dist (X i ω) (Y i ω)} ≤ ENNReal.ofReal δ) :
    IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (X i))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ,hδ,hbudget⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne'
    (fun _ : ℕ=>(2:ℝ≥0∞)) (fun _=>by norm_num)
  let r := fun n:ℕ => (1/2:ℝ)^n
  have hrpos (n:ℕ) : 0<r n := by dsimp [r]; positivity
  have hrlim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex (n:ℕ) := happrox (r n) (δ n) (hrpos n) (by exact_mod_cast hδ n)
  choose Y hYm hYtight hbad using hex
  have hk (n:ℕ) : ∃ K : Set E, IsCompact K ∧
      ∀i, ((P i:Measure Ω).map (Y n i)) Kᶜ ≤ (δ n:ℝ≥0∞) := by
    obtain ⟨K,hK,hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hYtight n)
      (δ n) (by exact_mod_cast hδ n)
    exact ⟨K,hK,fun i=>hKm _ ⟨i,rfl⟩⟩
  choose K hK hKm using hk
  let S := ⋂n, Metric.cthickening (r n) (K n)
  have hSc : IsCompact S := isCompact_iInter_cthickening_of_tendsto_zero K hK r hrlim
  refine ⟨S,hSc,?_⟩
  rintro _ ⟨i,rfl⟩
  rw [Measure.map_apply (hX i) hSc.measurableSet.compl]
  have hsub : X i ⁻¹' Sᶜ ⊆ ⋃n, {ω | X i ω∉Metric.cthickening (r n) (K n)} := by
    intro ω hω
    simpa only [S,mem_preimage,mem_compl_iff,mem_iInter,not_forall,mem_iUnion,mem_setOf_eq] using hω
  apply ((measure_mono hsub).trans (measure_iUnion_le _)).trans
  apply le_trans (ENNReal.tsum_le_tsum (fun n=>?_)) hbudget.le
  have hsplit : {ω | X i ω∉Metric.cthickening (r n) (K n)} ⊆
      {ω | r n<dist (X i ω) (Y n i ω)} ∪ (Y n i ⁻¹' (K n)ᶜ) := by
    intro ω hω
    by_cases hy : Y n i ω∈K n
    · left
      change r n<dist (X i ω) (Y n i ω)
      by_contra! hd
      exact hω (Metric.mem_cthickening_of_dist_le _ _ _ _ hy hd)
    · exact Or.inr hy
  calc
    (P i:Measure Ω) {ω | X i ω∉Metric.cthickening (r n) (K n)} ≤
        (P i:Measure Ω) {ω | r n<dist (X i ω) (Y n i ω)} +
        (P i:Measure Ω) (Y n i ⁻¹' (K n)ᶜ) :=
      (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ (δ n:ℝ≥0∞)+(δ n:ℝ≥0∞) := by
      apply add_le_add
      · simpa using hbad n i
      · rw [←Measure.map_apply (hYm n i) (hK n).measurableSet.compl]
        exact hKm n i
    _ = 2*(δ n:ℝ≥0∞) := by rw [two_mul]

end
end LSV
