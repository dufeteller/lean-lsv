import LSV.LocalizedContinuousMartingaleStopping
import Mathlib.Probability.Process.LocalProperty

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Capping an extended stopping time at the terminal point of a compact
ordered horizon produces a finite stopping time. -/
theorem stoppingTime_cap_top {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] [OrderTop ι]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (τ : Ω → WithTop ι) (hτ : IsStoppingTime ℱ τ) :
    IsStoppingTime ℱ (fun ω => (((τ ω).untopD (⊤:ι):ι) : WithTop ι)) := by
  intro t
  by_cases ht : t = ⊤
  · subst t
    simp only [WithTop.coe_le_coe, le_top, Set.ofPred_true, MeasurableSet.univ]
  · have he : {ω | (((τ ω).untopD (⊤:ι):ι) : WithTop ι) ≤ t} = {ω | τ ω ≤ t} := by
      ext ω
      cases h : τ ω with
      | top => simp [h, ht, top_le_iff]
      | coe u => simp [h]
    rw [he]
    exact hτ t

theorem withTop_cap_top_monotone {ι : Type*} [LinearOrder ι] [OrderTop ι] :
    Monotone (fun u : WithTop ι => u.untopD ⊤) := by
  intro u v huv
  cases u with
  | top => have hv : v = ⊤ := top_le_iff.mp huv; simp [hv]
  | coe u => cases v with
    | top => simp
    | coe v => simpa only [WithTop.untopD_coe, WithTop.coe_le_coe] using huv

/-- The standard `Locally` predicate supplies genuine finite stopped
martingales on the compact horizon when the process starts from zero. The
localizer and its exhaustion are derived, rather than supplied as a new
square-integrable hypothesis. -/
theorem locally_martingale_exists_compact_stops
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] [OrderTop ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM0 : ∀ ω, M ⊥ ω = 0)
    (hM : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ M μ) :
    ∃ τ : ℕ → Ω → ι,
      (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ι))) ∧
      (∀ᵐ ω ∂μ, Monotone (τ · ω)) ∧
      (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, τ n ω = ⊤) ∧
      ∀ n, Martingale (fun t ω => M (min t (τ n ω)) ω) ℱ μ := by
  letI : Nonempty ι := ⟨⊥⟩
  obtain ⟨ρ, hρ, hm⟩ := hM
  let τ := fun n ω => (ρ n ω).untopD ⊤
  refine ⟨τ, fun n => stoppingTime_cap_top ℱ (ρ n) (hρ.isStoppingTime n), ?_, ?_, ?_⟩
  · exact hρ.mono.mono (fun ω hω => withTop_cap_top_monotone.comp hω)
  · filter_upwards [hρ.tendsto_top] with ω hω
    have he : ∀ᶠ n in atTop, (↑(⊤:ι) : WithTop ι) < ρ n ω :=
      hω.eventually (eventually_gt_nhds (show (↑(⊤:ι):WithTop ι) < ⊤ by simp))
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    refine ⟨N, fun n hn => ?_⟩
    have hh := hN n hn
    cases h : ρ n ω with
    | top => simp [τ, h]
    | coe u => exact False.elim (not_lt_of_ge (show u ≤ (⊤:ι) from le_top)
        (by simpa [h] using hh))
  · intro n
    have he : stoppedProcess (fun t => {ω | ⊥ < ρ n ω}.indicator (M t)) (ρ n) =
        (fun t ω => M (min t (τ n ω)) ω) := by
      funext t ω
      cases h : ρ n ω with
      | top => simp [stoppedProcess, τ, h]
      | coe u =>
        by_cases hu : u = ⊥
        · simp only [stoppedProcess, h, ← WithTop.coe_min,
            WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          simp only [τ, h, WithTop.untopD_coe, hu, min_eq_right bot_le, hM0]
          simp [hM0]
        · have hup : (⊥:ι) < u := bot_lt_iff_ne_bot.mpr hu
          simp only [stoppedProcess, h, ← WithTop.coe_min,
            WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          simp [τ, h, hu]
    rw [← he]
    exact hm n

end
end LSV
