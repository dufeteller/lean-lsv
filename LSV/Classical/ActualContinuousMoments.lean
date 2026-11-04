import LSV.ActualContinuousMoments
import LSV.Classical.ActualMomentL1Limit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Continuous moments constructed from the actual finite laws, on the
already selected subsequence. Their a.e. representative is the SAME density
used for every nonlinear flux, and their initial value is the original law. -/
theorem actual_continuous_moment_limit (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hp : PeriodicXY φ g.initial.Lx g.initial.Ly) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 g.T) ∧
      TendstoUniformlyOn (fun n => (S.trajectory (L.index n)).momentInterpolant φ)
        F atTop (Icc 0 g.T) ∧
      F =ᵐ[compactTimeMeasure g.T] S.densityMoment L φ ∧
      F 0=densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ := by
  let f : ℕ → ℝ → ℝ := fun n => (S.trajectory (L.index n)).momentInterpolant φ
  obtain ⟨hfi,hmi,hL1⟩ := S.actual_moment_L1_limit L φ hφ
  have hm : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u v : ℝ, u ∈ Icc 0 g.T → v ∈ Icc 0 g.T → |v-u| ≤ δ → |f n v-f n u| ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := S.actual_continuous_moment_pointwise_modulus hg φ hφ hp ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [L.strict_index.tendsto_atTop.eventually h] with n hn
    intro u v _ _ huv
    exact hn u v huv
  have hc := uniformCauchyOn_of_L1_cauchy_and_time_modulus g.T g.positive_T f hfi
    (time_L1_cauchy_of_limit g.T f (S.densityMoment L φ) hfi hmi hL1) hm
  obtain ⟨F,hF,hU⟩ := exists_continuous_time_limit g.T f hc hm
  obtain ⟨hiF,hFL1⟩ := uniform_time_limit_L1 g.T g.positive_T f F hfi hF hU
  refine ⟨F,hF,hU,time_L1_limit_unique g.T f F (S.densityMoment L φ) hfi hiF hmi hFL1 hL1,?_⟩
  have ht : Tendsto (fun n => f n 0) atTop (𝓝 (F 0)) :=
    hU.tendsto_at ⟨le_rfl,g.positive_T.le⟩
  have he : (fun n => f n 0) = (fun _ : ℕ => densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ) := by
    funext n
    exact (S.trajectory (L.index n)).momentInterpolant_initial φ
  rw [he] at ht
  exact (tendsto_nhds_unique ht tendsto_const_nhds)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
