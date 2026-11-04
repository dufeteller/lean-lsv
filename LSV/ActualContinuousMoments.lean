import LSV.ActualMomentL1Limit

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An actual L1 limit supplies the Cauchy estimate; no extra compactness
or convergence assumption is needed. -/
theorem time_L1_cauchy_of_limit (T : ℝ) (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ)
    (hf : ∀ n, Integrable (f n) (compactTimeMeasure T))
    (hF : Integrable F (compactTimeMeasure T))
    (hlim : Tendsto (fun n => ∫ t, |f n t-F t| ∂compactTimeMeasure T) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (∫ t, |f n t-f m t| ∂compactTimeMeasure T) < ε := by
  intro ε hε
  have hh := hlim.eventually (eventually_lt_nhds (show (0:ℝ)<ε/3 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨N,?_⟩
  intro n hn m hm
  have hi1 : Integrable (fun t => |f n t-F t|) (compactTimeMeasure T) := ((hf n).sub hF).abs
  have hi2 : Integrable (fun t => |f m t-F t|) (compactTimeMeasure T) := ((hf m).sub hF).abs
  have hb : (∫ t, |f n t-f m t| ∂compactTimeMeasure T) ≤
      (∫ t, |f n t-F t| ∂compactTimeMeasure T)+(∫ t, |f m t-F t| ∂compactTimeMeasure T) := by
    rw [← integral_add hi1 hi2]
    apply integral_mono ((hf n).sub (hf m)).abs (hi1.add hi2)
    intro t
    have h := abs_sub_le (f n t) (F t) (f m t)
    rwa [abs_sub_comm (F t) (f m t)] at h
  have hn' := hN n hn
  have hm' := hN m hm
  linarith

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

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
end SelectedFiniteDensitySequence
end
end LSV
