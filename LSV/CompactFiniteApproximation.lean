import LSV.ActualMomentTimeApproximation
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact

open MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Bounded coefficients of finitely many fixed vectors form a compact set.
No compactness of the original density family is assumed. -/
theorem compact_finite_span {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : ι → E) (V : ℝ) :
    IsCompact ((fun c : ι → ℝ => ∑ i, c i • b i) '' Icc (fun _ => -V) (fun _ => V)) := by
  have hc : Continuous (fun c : ι → ℝ => ∑ i, c i • b i) := by
    apply continuous_finset_sum
    intro i _
    exact (continuous_apply i).smul continuous_const
  exact isCompact_Icc.image hc

/-- Uniform approximability by compact sets implies actual total
boundedness in the target metric, with no convergence postulated. -/
theorem totallyBounded_of_compact_approximations {E : Type*} [PseudoMetricSpace E] (s : Set E)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ x ∈ s, ∃ y ∈ K, dist x y ≤ ε) : TotallyBounded s := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨K,hK,happrox⟩ := ha (ε/4) (by positivity)
  obtain ⟨A,hA,hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (half_pos hε)
  refine ⟨A,hA,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := happrox x hx
  have hh := hcover hy
  simp only [Set.mem_iUnion,Metric.mem_ball] at hh ⊢
  obtain ⟨z,hz,hyz⟩ := hh
  refine ⟨z,hz,?_⟩
  have ht := dist_triangle x y z
  linarith

/-- Once the compact approximations are supplied with proofs, completeness
extracts a genuine convergent subsequence in the same metric. -/
theorem subsequence_of_compact_approximations {E : Type*} [MetricSpace E] [CompleteSpace E]
    (u : ℕ → E) (ha : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ n, ∃ y ∈ K, dist (u n) y ≤ ε) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ v : E, Tendsto (u ∘ f) atTop (𝓝 v) := by
  have ht : TotallyBounded (Set.range u) := by
    apply totallyBounded_of_compact_approximations
    intro ε hε
    obtain ⟨K,hK,happrox⟩ := ha ε hε
    refine ⟨K,hK,?_⟩
    rintro x ⟨n,rfl⟩
    exact happrox n
  have hc := ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨v,_,f,hf,hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨f,hf,v,hlim⟩
end
end LSV
