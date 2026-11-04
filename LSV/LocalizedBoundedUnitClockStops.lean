import LSV.LocalizedContinuousLevelStops
import LSV.LocalizedContinuousMartingaleStopping

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A single initial-time null set suffices to choose a continuous process
which starts at zero everywhere. This is not a different exceptional set at
each time, and the indicator is already measurable in the initial filtration. -/
def initialZeroVersion {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (t : Icc (0:ℝ) T) (ω : Ω) : ℝ :=
  {ω | M ⊥ ω=0}.indicator (M t) ω

theorem initialZeroVersion_initial {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (ω : Ω) : initialZeroVersion M ⊥ ω=0 := by
  by_cases h:M ⊥ ω=0
  · simp [initialZeroVersion,h]
  · simp [initialZeroVersion,h]

theorem initialZeroVersion_continuous {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω)) (ω : Ω) :
    Continuous (fun t=>initialZeroVersion M t ω) := by
  by_cases h:M ⊥ ω=0
  · simpa [initialZeroVersion,h] using hc ω
  · simpa [initialZeroVersion,h] using
      (continuous_const : Continuous (fun _ : Icc (0:ℝ) T=>(0:ℝ)))

theorem initialZeroVersion_adapted {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} [Fact ((0:ℝ)≤T)]
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance:MeasurableSpace Ω))
    (M : Icc (0:ℝ) T→Ω→ℝ) (ha : StronglyAdapted ℱ M) :
    StronglyAdapted ℱ (initialZeroVersion M) := by
  intro t
  exact (ha t).indicator (measurableSet_eq_fun
    (((ha ⊥).mono (ℱ.mono bot_le)).measurable) measurable_const)

theorem initialZeroVersion_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} [Fact ((0:ℝ)≤T)] (μ : Measure Ω)
    (M : Icc (0:ℝ) T→Ω→ℝ) (h0 : ∀ᵐω∂μ,M ⊥ ω=0) :
    ∀ᵐω∂μ,∀t,initialZeroVersion M t ω=M t ω :=
  h0.mono (fun ω h t=>by simp [initialZeroVersion,h])

theorem initialZeroVersion_martingale {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} [Fact ((0:ℝ)≤T)] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance:MeasurableSpace Ω))
    (M : Icc (0:ℝ) T→Ω→ℝ) (hM : Martingale M ℱ μ)
    (h0 : ∀ᵐω∂μ,M ⊥ ω=0) : Martingale (initialZeroVersion M) ℱ μ := by
  apply hM.congr (initialZeroVersion_adapted ℱ M hM.stronglyAdapted)
  intro t
  exact (initialZeroVersion_ae_eq μ M h0).mono (fun _ h=>(h t).symm)

theorem initialZeroVersion_unit_clock {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} [Fact ((0:ℝ)≤T)] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance:MeasurableSpace Ω))
    (M : Icc (0:ℝ) T→Ω→ℝ) (ha : StronglyAdapted ℱ M)
    (h0 : ∀ᵐω∂μ,M ⊥ ω=0)
    (hQ : Martingale (fun t ω=>(M t ω)^2-t.1) ℱ μ) :
    Martingale (fun t ω=>(initialZeroVersion M t ω)^2-t.1) ℱ μ := by
  apply hQ.congr
  · intro t
    exact ((initialZeroVersion_adapted ℱ M ha t).pow 2).sub stronglyMeasurable_const
  · intro t
    exact (initialZeroVersion_ae_eq μ M h0).mono (fun _ h=>by dsimp only;rw [h t])

namespace OriginalLSVCoefficientValues

/-- Actual bounded localizations of a continuous unit-clock martingale.
The stopping times, their exhaustion, bounded stopped paths and stopped
quadratic compensators are all conclusions. -/
theorem continuous_unit_clock_level_stops
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T→Ω→ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ω,Continuous (M · ω)) (h0 : ∀ω,M ⊥ ω=0)
    (hQ : Martingale (fun t ω=>(M t ω)^2-t.1) ℱ μ) :
    ∃σ : ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime ℱ (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ω,Monotone (σ · ω)) ∧
      (∀ω,∃N:ℕ,∀n≥N,σ n ω=⊤) ∧
      (∀n t ω,|M (min t (σ n ω)) ω|≤(n+1:ℝ)) ∧
      (∀n,Martingale (fun t ω=>M (min t (σ n ω)) ω) ℱ μ) ∧
      (∀n,Martingale (fun t ω=>(M (min t (σ n ω)) ω)^2-(min t (σ n ω)).1) ℱ μ) := by
  let σ:=fun n : ℕ=>continuousLevelStop M hc (n+1:ℝ)
  have hs (n : ℕ) : IsStoppingTime ℱ (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))):=
    continuousLevelStop_isStoppingTime ℱ M hc hM.stronglyAdapted (n+1:ℝ)
  refine ⟨σ,hs,?_,?_,?_,?_,?_⟩
  · intro ω m n hmn
    apply continuousLevelStop_monotone M hc ω
    exact_mod_cast Nat.add_le_add_right hmn 1
  · exact continuousLevelStop_exhausts M hc
  · intro n t ω
    apply continuousLevelStop_bound M hc _ (by positivity) ω _ t
    rw [h0 ω,abs_zero]
    positivity
  · intro n
    exact d.continuous_martingale_stopped hT μ ℱ M hM hc (σ n) (hs n)
  · intro n
    exact d.continuous_martingale_stopped hT μ ℱ _ hQ
      (fun ω=>((hc ω).pow 2).sub continuous_subtype_val) (σ n) (hs n)

end OriginalLSVCoefficientValues
end
end LSV
