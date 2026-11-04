import LSV.LocalizedContinuousMartingaleStopping
import LSV.LocalizedEnergyStoppingTimes

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A common localizing sequence for `M` and `M²-A` can be refined into
genuine square-integrable stopped drivers by crossing levels of the actual
continuous increasing compensator. No expected terminal bracket, maximal
bound, or square-integrable localization is assumed. -/
theorem local_quadratic_driver_squareIntegrable_localization
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0:ℝ) d.T → Ω → ℝ)
    (hMc : ∀ ω, Continuous (M · ω)) (hAa : StronglyAdapted ℱ A)
    (hAc : ∀ ω, Continuous (A · ω)) (hAm : ∀ ω, Monotone (A · ω))
    (hA0 : ∀ ω, A ⟨0, le_rfl, hT.le⟩ ω = 0)
    (τ : ℕ → Ω → Icc (0:ℝ) d.T)
    (hτ : ∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0:ℝ) d.T))))
    (hτm : ∀ᵐ ω ∂μ, Monotone (τ · ω))
    (hτend : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n ω).1 = d.T)
    (hM : ∀ n, Martingale (fun t ω => M (min t (τ n ω)) ω) ℱ μ)
    (hQ : ∀ n, Martingale
      (fun t ω => (M (min t (τ n ω)) ω)^2 - A (min t (τ n ω)) ω) ℱ μ) :
    ∃ σ : ℕ → Ω → Icc (0:ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun ω => (σ n ω : WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ n ω, σ n ω ≤ τ n ω) ∧
      (∀ᵐ ω ∂μ, Monotone (σ · ω)) ∧
      (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (σ n ω).1 = d.T) ∧
      (∀ n t ω, 0 ≤ A (min t (σ n ω)) ω ∧ A (min t (σ n ω)) ω ≤ (n+1:ℝ)) ∧
      ∀ n, Martingale (fun t ω => M (min t (σ n ω)) ω) ℱ μ ∧
        Martingale (fun t ω => (M (min t (σ n ω)) ω)^2 - A (min t (σ n ω)) ω) ℱ μ ∧
        ∀ t, MemLp (fun ω => M (min t (σ n ω)) ω) 2 μ := by
  letI : Fact ((0:ℝ) ≤ d.T) := ⟨hT.le⟩
  let I := Icc (0:ℝ) d.T
  let σ := fun (n:ℕ) ω => min (τ n ω) (energyLevelStop A (n+1:ℝ) ω)
  have hσ (n:ℕ) : IsStoppingTime ℱ (fun ω => (σ n ω : WithTop I)) := by
    simpa only [σ, WithTop.coe_min] using
      (hτ n).min (energyLevelStop_isStoppingTime ℱ A hAa hAc hAm (n+1:ℝ))
  have hle (n:ℕ) (ω:Ω) : σ n ω ≤ τ n ω := min_le_left _ _
  have hbound (n:ℕ) (t:I) (ω:Ω) :
      0 ≤ A (min t (σ n ω)) ω ∧ A (min t (σ n ω)) ω ≤ (n+1:ℝ) := by
    constructor
    · calc
        0 = A ⟨0,le_rfl,hT.le⟩ ω := (hA0 ω).symm
        _ ≤ A (min t (σ n ω)) ω := hAm ω
          (show (⟨0,le_rfl,hT.le⟩:I) ≤ min t (σ n ω) from (min t (σ n ω)).2.1)
    · exact (hAm ω ((min_le_right _ _).trans (min_le_right _ _))).trans
        (energyLevelStop_value_le A hAc (n+1:ℝ) ω (by
          change A ⟨0, le_rfl, hT.le⟩ ω ≤ _
          rw [hA0 ω]; positivity))
  refine ⟨σ, hσ, hle, ?_, ?_, hbound, ?_⟩
  · filter_upwards [hτm] with ω hω
    exact hω.min (fun n m hnm => energyLevelStop_mono_level A ω
      (show (n+1:ℝ) ≤ (m+1:ℝ) by exact_mod_cast Nat.add_le_add_right hnm 1))
  · filter_upwards [hτend] with ω hω
    obtain ⟨N,hN⟩ := hω
    obtain ⟨K,hK⟩ := energyLevelStop_exhausts A hAm ω
    refine ⟨max N K, fun n hn => ?_⟩
    have h1 := hN n ((le_max_left N K).trans hn)
    have h2 := hK n ((le_max_right N K).trans hn)
    change min (τ n ω).1 (energyLevelStop A (n+1:ℝ) ω).1 = d.T
    rw [h1, h2]; simp
  · intro n
    have he (t:I) (ω:Ω) : min (min t (σ n ω)) (τ n ω) = min t (σ n ω) :=
      min_eq_left ((min_le_right _ _).trans (hle n ω))
    have hMs := d.continuous_martingale_stopped hT μ ℱ
      (fun t ω => M (min t (τ n ω)) ω) (hM n)
      (fun ω => (hMc ω).comp (continuous_id.min continuous_const)) (σ n) (hσ n)
    have hQs := d.continuous_martingale_stopped hT μ ℱ
      (fun t ω => (M (min t (τ n ω)) ω)^2 - A (min t (τ n ω)) ω) (hQ n)
      (fun ω => (((hMc ω).comp (continuous_id.min continuous_const)).pow 2).sub
        ((hAc ω).comp (continuous_id.min continuous_const))) (σ n) (hσ n)
    simp only [he] at hMs hQs
    refine ⟨hMs, hQs, ?_⟩
    intro t
    have hAs : StronglyAdapted ℱ (fun t ω => A (min t (σ n ω)) ω) := by
      have hh := hAa.stoppedProcess hAc (hσ n)
      convert hh using 1
      funext t ω
      unfold stoppedProcess
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe]
    have hAi : Integrable (fun ω => A (min t (σ n ω)) ω) μ := by
      apply (integrable_const (n+1:ℝ)).mono'
        (((hAs t).mono (ℱ.le t)).aestronglyMeasurable)
      apply ae_of_all
      intro ω
      rw [Real.norm_of_nonneg (hbound n t ω).1]
      exact (hbound n t ω).2
    apply (memLp_two_iff_integrable_sq
      (((hMs.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable)).mpr
    convert (hQs.integrable t).add hAi using 1
    funext ω
    change (M (min t (σ n ω)) ω)^2 =
      (M (min t (σ n ω)) ω)^2 - A (min t (σ n ω)) ω + A (min t (σ n ω)) ω
    ring

end OriginalLSVCoefficientValues
end
end LSV
