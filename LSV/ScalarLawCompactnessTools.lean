import LSV.ScalarSmoothTestSeparation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences

open MeasureTheory Set Filter Topology
open scoped Topology ContDiff BoundedContinuousFunction Uniformity
set_option autoImplicit false
namespace LSV
noncomputable section

/-- On a compact domain, a topological embedding also induces the uniform
structure. This lets separating test moments control the narrow topology. -/
theorem compact_isUniformInducing_of_isEmbedding
    {A B : Type*} [UniformSpace A] [CompactSpace A] [UniformSpace B]
    {f : A → B} (hf : IsEmbedding f) : IsUniformInducing f := by
  apply isUniformInducing_iff_uniformSpace.mpr
  exact unique_uniformity_of_compact hf.isInducing.eq_induced.symm rfl

theorem equicontinuous_pi_of_coordinates {ι X J : Type*} [TopologicalSpace X]
    (F : ι → X → J → ℝ)
    (h : ∀ j, Equicontinuous (fun i x => F i x j)) : Equicontinuous F := by
  rw [Pi.uniformSpace_eq]
  apply equicontinuous_iInf_rng.mpr
  intro j
  letI : UniformSpace (J → ℝ) := UniformSpace.comap (fun f => f j) inferInstance
  have hu : IsUniformInducing (fun f : J → ℝ => f j) := ⟨rfl⟩
  exact hu.equicontinuous_iff.mpr (h j)

/-- Finite exceptional indices do not obstruct equicontinuity. -/
theorem equicontinuous_of_eventual_lipschitz {X : Type*} [PseudoMetricSpace X]
    (F : ℕ → X → ℝ) (hc : ∀ n, Continuous (F n))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᶠ n in atTop, ∀ x y, |F n x-F n y|≤C*dist x y) :
    Equicontinuous F := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ n∈Finset.range N, dist (F n x) (F n y)<ε := by
    apply (eventually_all_finset _).mpr
    intro n hn
    exact (hc n).continuousAt.eventually (Metric.ball_mem_nhds _ hε) |>.mono (fun y hy => by
      simpa only [Metric.mem_ball,dist_comm] using hy)
  have hlarge : ∀ᶠ y in 𝓝 x, dist x y<ε/(C+1) := by
    have hh : ∀ᶠ y in 𝓝 x, y∈Metric.ball x (ε/(C+1)) :=
      Metric.ball_mem_nhds x (div_pos hε (by linarith))
    exact hh.mono (fun y hy => by simpa only [Metric.mem_ball,dist_comm] using hy)
  filter_upwards [hsmall,hlarge] with y hy hd
  intro n
  by_cases hn : n<N
  · exact hy n (Finset.mem_range.mpr hn)
  · have hb := hN n (Nat.le_of_not_gt hn) x y
    have hh : C*dist x y<ε := by
      have hh := (lt_div_iff₀ (by linarith : 0<C+1)).mp hd
      nlinarith [dist_nonneg (x := x) (y := y)]
    exact (show dist (F n x) (F n y)≤C*dist x y from
      by simpa only [Real.dist_eq] using hb).trans_lt hh

/-- A continuous separating family of real tests detects equicontinuity
on a compact metric range. -/
theorem compact_equicontinuous_of_separating_tests
    {A X J I : Type*} [MetricSpace A] [CompactSpace A] [TopologicalSpace X]
    (φ : A → J → ℝ) (hc : Continuous φ) (hi : Function.Injective φ)
    (F : I → X → A)
    (he : ∀ j, Equicontinuous (fun i x => φ (F i x) j)) :
    Equicontinuous F := by
  have hu := compact_isUniformInducing_of_isEmbedding (hc.isClosedEmbedding hi).isEmbedding
  exact hu.equicontinuous_iff.mpr
    (equicontinuous_pi_of_coordinates (fun i x => φ (F i x)) he)

end
end LSV
