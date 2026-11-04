import LSV.CompactFiniteApproximation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Compact approximations need only cover a tail of the sequence. The
finite exceptional prefix is retained explicitly as a compact set. -/
theorem subsequence_of_eventual_compact_approximations
    {E : Type*} [MetricSpace E] [CompleteSpace E] (u : ℕ→E)
    (ha : ∀ ε : ℝ,0<ε→∃ K : Set E,IsCompact K ∧ ∃ N : ℕ,
      ∀ n,N≤n→∃ y∈K,dist (u n) y≤ε) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ v : E,Tendsto (u ∘ σ) atTop (𝓝 v) := by
  apply subsequence_of_compact_approximations u
  intro ε hε
  obtain ⟨K,hK,N,happrox⟩:=ha ε hε
  let P:=u '' Iio N
  have hP : IsCompact P:=(Set.finite_Iio N).image u |>.isCompact
  refine ⟨P∪K,hP.union hK,?_⟩
  intro n
  by_cases hn : n<N
  · exact ⟨u n,Or.inl ⟨n,hn,rfl⟩,by simpa using hε.le⟩
  · obtain ⟨y,hy,hd⟩:=happrox n (le_of_not_gt hn)
    exact ⟨y,Or.inr hy,hd⟩

/-- Eventual compact approximations give total boundedness of the full range;
the finitely many small indices need no temporal regularity. -/
theorem totallyBounded_of_eventual_compact_approximations
    {E : Type*} [PseudoMetricSpace E] (u : ℕ→E)
    (ha : ∀ ε : ℝ,0<ε→∃ K : Set E,IsCompact K ∧ ∃ N : ℕ,
      ∀ n,N≤n→∃ y∈K,dist (u n) y≤ε) : TotallyBounded (range u) := by
  apply totallyBounded_of_compact_approximations
  intro ε hε
  obtain ⟨K,hK,N,happrox⟩:=ha ε hε
  let P:=u '' Iio N
  have hP : IsCompact P:=(Set.finite_Iio N).image u |>.isCompact
  refine ⟨P∪K,hP.union hK,?_⟩
  rintro x ⟨n,rfl⟩
  by_cases hn : n<N
  · exact ⟨u n,Or.inl ⟨n,hn,rfl⟩,by simpa using hε.le⟩
  · obtain ⟨y,hy,hd⟩:=happrox n (le_of_not_gt hn)
    exact ⟨y,Or.inr hy,hd⟩

/-- A uniform bounded-Lipschitz family on a compact domain has compact
closure in the uniform norm. No convergence assumption is used. -/
theorem bounded_lipschitz_family_compact_closure
    {α ι : Type*} [MetricSpace α] [CompactSpace α]
    (f : ι→α→ᵇℝ) (B : ℝ) (K : ℝ≥0)
    (hb : ∀ i x,|f i x|≤B) (hl : ∀ i,LipschitzWith K (f i)) :
    IsCompact (closure (range f)) := by
  have he:=(LipschitzWith.uniformEquicontinuous (fun i x=>f i x) K hl).equicontinuous
  have he' : Equicontinuous ((↑) : range f→α→ℝ) := by
    have hh:=he.comp (fun g : range f=>g.property.choose)
    convert hh using 1
    funext g x
    exact congrArg (fun q : α→ᵇℝ=>q x) g.property.choose_spec.symm
  exact BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc (range f)
    (by rintro g x ⟨i,rfl⟩; exact abs_le.mp (hb i x)) he'

/-- Local L1 compactness follows from quantitative approximation by actual
bounded-Lipschitz functions. Both the equicontinuity and error may hold only
for large indices, as required for tests on expanding tori. -/
theorem L1_subsequence_of_eventual_lipschitz_approximations
    {α : Type*} [MetricSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (u : ℕ→Lp ℝ 1 μ) (F : ℕ→ℕ→α→ᵇℝ) (r : ℕ→ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hF : ∀ m,∃ N : ℕ,∃ B : ℝ,∃ K : ℝ≥0,
      (∀ n,N≤n→∀ x,|F m n x|≤B) ∧
      (∀ n,N≤n→LipschitzWith K (F m n)) ∧
      (∀ n,N≤n→dist (u n) (BoundedContinuousFunction.toLp 1 μ ℝ (F m n))≤r m)) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ v : Lp ℝ 1 μ,Tendsto (u ∘ σ) atTop (𝓝 v) := by
  apply subsequence_of_eventual_compact_approximations u
  intro ε hε
  obtain ⟨m,hm⟩:=Filter.Eventually.exists (hr.eventually (gt_mem_nhds hε))
  obtain ⟨N,B,K,hb,hl,he⟩:=hF m
  let G : {n : ℕ // N≤n}→α→ᵇℝ:=fun n=>F m n
  have hc : IsCompact (closure (range G)):=bounded_lipschitz_family_compact_closure G B K
    (fun n x=>hb n n.property x) (fun n=>hl n n.property)
  let A:=BoundedContinuousFunction.toLp (E:=ℝ) 1 μ ℝ
  refine ⟨A '' closure (range G),hc.image A.continuous,N,?_⟩
  intro n hn
  refine ⟨A (F m n),⟨F m n,subset_closure ?_,rfl⟩,(he n hn).trans hm.le⟩
  exact ⟨⟨n,hn⟩,rfl⟩

/-- The Arzelà–Ascoli criterion with equicontinuity, without imposing a
common global Lipschitz constant on the smoothed laws. -/
theorem bounded_equicontinuous_family_compact_closure
    {α ι : Type*} [MetricSpace α] [CompactSpace α]
    (f : ι→α→ᵇℝ) (B : ℝ) (hb : ∀ i x,|f i x|≤B)
    (he : Equicontinuous (fun i x=>f i x)) :
    IsCompact (closure (range f)) := by
  have he' : Equicontinuous ((↑) : range f→α→ℝ) := by
    have hh:=he.comp (fun g : range f=>g.property.choose)
    convert hh using 1
    funext g x
    exact congrArg (fun q : α→ᵇℝ=>q x) g.property.choose_spec.symm
  exact BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc (range f)
    (by rintro g x ⟨i,rfl⟩; exact abs_le.mp (hb i x)) he'

theorem L1_subsequence_of_eventual_equicontinuous_approximations
    {α : Type*} [MetricSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (u : ℕ→Lp ℝ 1 μ) (F : ℕ→ℕ→α→ᵇℝ) (r : ℕ→ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hF : ∀ m,∃ N : ℕ,∃ B : ℝ,
      (∀ n,N≤n→∀ x,|F m n x|≤B) ∧
      Equicontinuous (fun n : {n : ℕ // N≤n}=>fun x=>F m n x) ∧
      (∀ n,N≤n→dist (u n) (BoundedContinuousFunction.toLp 1 μ ℝ (F m n))≤r m)) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ v : Lp ℝ 1 μ,Tendsto (u ∘ σ) atTop (𝓝 v) := by
  apply subsequence_of_eventual_compact_approximations u
  intro ε hε
  obtain ⟨m,hm⟩:=Filter.Eventually.exists (hr.eventually (gt_mem_nhds hε))
  obtain ⟨N,B,hb,he,ha⟩:=hF m
  let G : {n : ℕ // N≤n}→α→ᵇℝ:=fun n=>F m n
  have hc : IsCompact (closure (range G)):=bounded_equicontinuous_family_compact_closure G B
    (fun n x=>hb n n.property x) he
  let A:=BoundedContinuousFunction.toLp (E:=ℝ) 1 μ ℝ
  refine ⟨A '' closure (range G),hc.image A.continuous,N,?_⟩
  intro n hn
  refine ⟨A (F m n),⟨F m n,subset_closure ?_,rfl⟩,(ha n hn).trans hm.le⟩
  exact ⟨⟨n,hn⟩,rfl⟩

end
end LSV
