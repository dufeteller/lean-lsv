import LSV.CompactFiniteApproximation
import LSV.GlobalL1Exhaustion
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Local metrics which recover the global distance up to an arbitrarily
small uniform error imply global precompactness. Covering centres are chosen
from the original sequence, so no extension of local limits is presumed. -/
theorem totallyBounded_range_of_local_distances
    {E ι : Type*} [PseudoMetricSpace E]
    (V : ι → Type*) [∀ i, PseudoMetricSpace (V i)]
    (u : ℕ → E) (v : ∀ i, ℕ → V i)
    (hv : ∀ i, TotallyBounded (range (v i)))
    (herror : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ n m,
      dist (u n) (u m) ≤ dist (v i n) (v i m) + ε) :
    TotallyBounded (range u) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := herror (ε/3) (by positivity)
  obtain ⟨A,hArange,hA,hcover⟩ :=
    Metric.finite_approx_of_totallyBounded (hv i) (ε/3) (by positivity)
  let pick : A → ℕ := fun x => (hArange x.property).choose
  have hpick (x : A) : v i (pick x) = x := (hArange x.property).choose_spec
  letI : Finite A := hA.to_subtype
  refine ⟨range (fun x : A => u (pick x)), finite_range _, ?_⟩
  rintro _ ⟨n,rfl⟩
  have hh := hcover (mem_range_self n)
  simp only [mem_iUnion, Metric.mem_ball] at hh ⊢
  obtain ⟨x,hx,hxn⟩ := hh
  refine ⟨u (pick ⟨x,hx⟩),⟨⟨x,hx⟩,rfl⟩,?_⟩
  have he := hi n (pick ⟨x,hx⟩)
  rw [hpick] at he
  dsimp at he
  linarith

/-- The limit is constructed by completeness in the global metric, rather
than assumed and subsequently shown to have small tails. -/
theorem subsequence_of_local_distances
    {E ι : Type*} [MetricSpace E] [CompleteSpace E]
    (V : ι → Type*) [∀ i, PseudoMetricSpace (V i)]
    (u : ℕ → E) (v : ∀ i, ℕ → V i)
    (hv : ∀ i, TotallyBounded (range (v i)))
    (herror : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ n m,
      dist (u n) (u m) ≤ dist (v i n) (v i m) + ε) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : E,
      Tendsto (u ∘ σ) atTop (𝓝 p) := by
  have ht := totallyBounded_range_of_local_distances V u v hv herror
  have hc := ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨p,_,σ,hσ,hp⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  exact ⟨σ,hσ,p,hp⟩

/-- Uniform spatial/time tails and local L1 precompactness construct global
L1 precompactness. Neither a global limit nor its integrability is assumed. -/
theorem global_L1_totallyBounded_of_local_tight
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hlocal : ∀ i, TotallyBounded
      (range (fun n => ((hf n).restrict (s := A i)).toL1 (f n))))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ n,
      (∫ x in (A i)ᶜ, |f n x| ∂μ) ≤ ε) :
    TotallyBounded (range (fun n => (hf n).toL1 (f n))) := by
  apply totallyBounded_range_of_local_distances
    (fun i => Lp ℝ 1 (μ.restrict (A i)))
    (fun n => (hf n).toL1 (f n))
    (fun i n => ((hf n).restrict (s := A i)).toL1 (f n)) hlocal
  intro ε hε
  obtain ⟨i,hi⟩ := htight (ε/2) (half_pos hε)
  refine ⟨i,?_⟩
  intro n m
  simp only [actual_toL1_distance]
  have hsum := integral_add_compl (hA i) ((hf n).sub (hf m)).abs
  have hb := integral_mono ((hf n).sub (hf m)).abs.restrict
    (((hf n).abs.restrict (s := (A i)ᶜ)).add ((hf m).abs.restrict (s := (A i)ᶜ)))
    (fun x => abs_sub (f n x) (f m x))
  simp only [Pi.add_apply,Pi.sub_apply] at hb
  rw [integral_add ((hf n).abs.restrict (s := (A i)ᶜ))
    ((hf m).abs.restrict (s := (A i)ᶜ))] at hb
  simp only [Pi.sub_apply] at hsum
  linarith [hi n,hi m]

/-- One actual global strong subsequence, constructed from local compactness
and uniform tails. The returned representative is integrable by membership
in the complete L1 space. -/
theorem global_L1_subsequence_of_local_tight
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hlocal : ∀ i, TotallyBounded
      (range (fun n => ((hf n).restrict (s := A i)).toL1 (f n))))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ n,
      (∫ x in (A i)ᶜ, |f n x| ∂μ) ≤ ε) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : Lp ℝ 1 μ,
      Tendsto (fun n => (hf (σ n)).toL1 (f (σ n))) atTop (𝓝 p) ∧
      Tendsto (fun n => ∫ x, |f (σ n) x - p x| ∂μ) atTop (𝓝 0) := by
  have ht := global_L1_totallyBounded_of_local_tight μ f hf A hA hlocal htight
  have hc := ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨p,_,σ,hσ,hp⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  refine ⟨σ,hσ,p,hp,?_⟩
  have hd : Tendsto (fun n => dist ((hf (σ n)).toL1 (f (σ n))) p) atTop (𝓝 0) := by
    simpa only [dist_self,Function.comp_apply] using hp.dist (tendsto_const_nhds (x := p))
  have he (n : ℕ) : dist ((hf (σ n)).toL1 (f (σ n))) p =
      ∫ x, |f (σ n) x-p x| ∂μ := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hf (σ n)).coeFn_toL1] with x hx
    simp only [Real.dist_eq,hx]
  simpa only [he] using hd

end
end LSV
