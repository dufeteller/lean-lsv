import LSV.Classical.EventualCompactApproximation
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences

open Set Filter Topology
open scoped UniformConvergence
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform compactness does not require continuity of the approximating
maps when the equicontinuity modulus holds after an index depending on the
requested accuracy. This is the form needed for centred torus laws. -/
theorem asymptotic_arzela_ascoli_totallyBounded
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (F : ℕ→X→Y)
    (hmod : ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∃ N : ℕ,
      ∀ n,N≤n→∀ x y,dist x y<δ→dist (F n x) (F n y)≤ε) :
    TotallyBounded (range (fun n=>UniformFun.ofFun (F n))) := by
  classical
  apply totallyBounded_of_eventual_compact_approximations
  intro ε hε
  obtain ⟨δ,hδ,N,hm⟩:=hmod ε hε
  obtain ⟨S,hSf,hSc⟩:=Metric.totallyBounded_iff.mp (isCompact_univ : IsCompact (univ : Set X)).totallyBounded δ hδ
  letI : Fintype S:=hSf.fintype
  have hcover : ∀ x : X,∃ s : S,dist x (s:X)<δ := by
    intro x
    have hx:=hSc (mem_univ x)
    simp only [mem_iUnion,Metric.mem_ball] at hx
    obtain ⟨s,hs,hd⟩:=hx
    exact ⟨⟨s,hs⟩,hd⟩
  choose c hc using hcover
  let A : (S→Y)→X→ᵤY:=fun f=>UniformFun.ofFun (fun x=>f (c x))
  have hAc : Continuous A:=by
    apply UniformContinuous.continuous
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    refine ⟨ε/2,by positivity,?_⟩
    intro f g hfg
    have hh : ∀ s : S,dist (f s) (g s)<ε/2:=by
      intro s
      exact (dist_le_pi_dist f g s).trans_lt hfg
    have hb : dist (A f) (A g)≤ε/2:=
      (UniformFun.dist_le (show 0≤ε/2 by positivity)).mpr (fun x=>(hh (c x)).le)
    exact hb.trans_lt (by linarith)
  refine ⟨A '' univ,(isCompact_univ : IsCompact (univ : Set (S→Y))).image hAc,N,?_⟩
  intro n hn
  let f : S→Y:=fun s=>F n s
  refine ⟨A f,⟨f,mem_univ _,rfl⟩,?_⟩
  exact (UniformFun.dist_le hε.le).mpr (fun x=>hm n hn x (c x) (hc x))

/-- Every uniformly convergent subsequence has a continuous limit under
an asymptotic modulus, even if no approximating map is continuous. -/
theorem continuous_of_uniform_limit_asymptotic_modulus
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (F : ℕ→X→Y) (f : X→Y)
    (hmod : ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∃ N : ℕ,
      ∀ n,N≤n→∀ x y,dist x y<δ→dist (F n x) (F n y)≤ε)
    (hu : TendstoUniformly F f atTop) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨δ,hδ,N,hm⟩:=hmod (ε/3) (by positivity)
  -- A common index controls both endpoints of every nearby pair.
  obtain ⟨n,hnN,hnclose⟩:=Filter.Eventually.exists
    ((eventually_ge_atTop N).and ((Metric.tendstoUniformly_iff.mp hu) (ε/3) (by positivity)))
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hmid:=hm n hnN x y (by simpa only [dist_comm] using hy)
  have htri:=dist_triangle4 (f x) (F n x) (F n y) (f y)
  have hx:=hnclose x
  have hy':=hnclose y
  rw [dist_comm (F n y) (f y)] at htri
  have hh : dist (f x) (f y)<ε:=by linarith
  simpa only [dist_comm] using hh

/-- A genuine continuous limit and a common uniformly convergent
subsequence, with continuity of the small-index maps never assumed. -/
theorem asymptotic_arzela_ascoli
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (F : ℕ→X→Y)
    (hmod : ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∃ N : ℕ,
      ∀ n,N≤n→∀ x y,dist x y<δ→dist (F n x) (F n y)≤ε) :
    ∃ f : C(X,Y),∃ σ : ℕ→ℕ,StrictMono σ ∧
      TendstoUniformly (fun n=>F (σ n)) f atTop := by
  have ht:=asymptotic_arzela_ascoli_totallyBounded F hmod
  have hc:=ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨f,_,σ,hσ,hl⟩:=hc.tendsto_subseq (fun n=>subset_closure (mem_range_self n))
  have hu : TendstoUniformly (fun n=>F (σ n)) (UniformFun.toFun f) atTop:=
    UniformFun.tendsto_iff_tendstoUniformly.mp hl
  have hm : ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∃ N : ℕ,
      ∀ n,N≤n→∀ x y,dist x y<δ→dist (F (σ n) x) (F (σ n) y)≤ε := by
    intro ε hε
    obtain ⟨δ,hδ,N,hm⟩:=hmod ε hε
    refine ⟨δ,hδ,N,?_⟩
    intro n hn
    exact hm (σ n) (hn.trans (hσ.id_le n))
  exact ⟨⟨UniformFun.toFun f,continuous_of_uniform_limit_asymptotic_modulus _ _ hm hu⟩,σ,hσ,hu⟩

end
end LSV
