import LSV.LocalizedCompactLocalizingSequence
import LSV.LocalizedLocalQuadraticDriver

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Two zero-started continuous local martingales admit a common actual
finite localizing sequence. This is derived from Mathlib's `Locally`
predicate, including its initial indicator convention. -/
theorem continuous_local_martingales_common_stops
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact ((0:ℝ) ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M N : Icc (0:ℝ) d.T → Ω → ℝ)
    (hMc : ∀ ω, Continuous (M · ω)) (hNc : ∀ ω, Continuous (N · ω))
    (hM0 : ∀ ω, M ⟨0,le_rfl,hT.le⟩ ω = 0)
    (hN0 : ∀ ω, N ⟨0,le_rfl,hT.le⟩ ω = 0)
    (hM : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ M μ)
    (hN : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ N μ) :
    ∃ τ : ℕ → Ω → Icc (0:ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (τ · ω)) ∧
      (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ n ≥ K, (τ n ω).1 = d.T) ∧
      ∀ n, Martingale (fun t ω => M (min t (τ n ω)) ω) ℱ μ ∧
        Martingale (fun t ω => N (min t (τ n ω)) ω) ℱ μ := by
  letI : Fact ((0:ℝ) ≤ d.T) := ⟨hT.le⟩
  obtain ⟨ρ, hρ, hρm, hρend, hρM⟩ := locally_martingale_exists_compact_stops μ ℱ M hM0 hM
  obtain ⟨σ, hσ, hσm, hσend, hσN⟩ := locally_martingale_exists_compact_stops μ ℱ N hN0 hN
  let τ := fun n ω => min (ρ n ω) (σ n ω)
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [τ, WithTop.coe_min] using (hρ n).min (hσ n)
  · filter_upwards [hρm, hσm] with ω hm hn
    exact hm.min hn
  · filter_upwards [hρend, hσend] with ω hm hn
    obtain ⟨K,hK⟩ := hm
    obtain ⟨L,hL⟩ := hn
    refine ⟨max K L, fun n hnn => ?_⟩
    dsimp only [τ]
    rw [hK n ((le_max_left K L).trans hnn), hL n ((le_max_right K L).trans hnn)]
    simp
  · intro n
    constructor
    · have hh := d.continuous_martingale_stopped hT μ ℱ _ (hρM n)
        (fun ω => (hMc ω).comp (continuous_id.min continuous_const)) (σ n) (hσ n)
      convert hh using 1
      funext t ω
      congr 1
      dsimp only [τ]
      ac_rfl
    · have hh := d.continuous_martingale_stopped hT μ ℱ _ (hσN n)
        (fun ω => (hNc ω).comp (continuous_id.min continuous_const)) (ρ n) (hρ n)
      convert hh using 1
      funext t ω
      congr 1
      dsimp only [τ]
      exact (min_assoc _ _ _).symm

/-- Square-integrable stopped drivers are constructed from local martingale
assumptions alone, rather than assumed. `A` is the actual continuous
increasing compensator. This theorem is independent of any LSV law or
superposition argument. -/
theorem local_martingale_compensator_exists_L2_stops
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact ((0:ℝ) ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0:ℝ) d.T → Ω → ℝ)
    (hMc : ∀ ω, Continuous (M · ω))
    (hM0 : ∀ ω, M ⟨0,le_rfl,hT.le⟩ ω = 0)
    (hAa : StronglyAdapted ℱ A) (hAc : ∀ ω, Continuous (A · ω))
    (hAm : ∀ ω, Monotone (A · ω))
    (hA0 : ∀ ω, A ⟨0,le_rfl,hT.le⟩ ω = 0)
    (hM : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ M μ)
    (hQ : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t ω => (M t ω)^2 - A t ω) μ) :
    ∃ σ : ℕ → Ω → Icc (0:ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun ω => (σ n ω : WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (σ · ω)) ∧
      (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (σ n ω).1 = d.T) ∧
      (∀ n t ω, 0 ≤ A (min t (σ n ω)) ω ∧ A (min t (σ n ω)) ω ≤ (n+1:ℝ)) ∧
      ∀ n, Martingale (fun t ω => M (min t (σ n ω)) ω) ℱ μ ∧
        Martingale (fun t ω => (M (min t (σ n ω)) ω)^2 - A (min t (σ n ω)) ω) ℱ μ ∧
        ∀ t, MemLp (fun ω => M (min t (σ n ω)) ω) 2 μ := by
  obtain ⟨τ,hτ,hτm,hτend,hτMQ⟩ := d.continuous_local_martingales_common_stops hT μ ℱ
    M (fun t ω => (M t ω)^2 - A t ω) hMc
    (fun ω => ((hMc ω).pow 2).sub (hAc ω)) hM0
    (fun ω => by rw [hM0 ω,hA0 ω]; norm_num) hM hQ
  obtain ⟨σ,hσ,-,hσm,hσend,hσb,hσMQ⟩ := d.local_quadratic_driver_squareIntegrable_localization
    hT μ ℱ M A hMc hAa hAc hAm hA0 τ hτ hτm hτend
    (fun n => (hτMQ n).1) (fun n => (hτMQ n).2)
  exact ⟨σ,hσ,hσm,hσend,hσb,hσMQ⟩

end OriginalLSVCoefficientValues
end
end LSV
