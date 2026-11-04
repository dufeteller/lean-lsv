import LSV.LocalizedEnergyStoppingTimes
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The whole continuous path stopped at a deterministic time. Its norm
is the supremum of the absolute value over the actual past, not the value
at the current time. -/
def continuousRunningPath {Ω : Type*} {T : ℝ}
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (t : Icc (0:ℝ) T) (ω : Ω) : C(Icc (0:ℝ) T,ℝ) :=
  ⟨fun s=>M (min s t) ω,(hc ω).comp (continuous_id.min continuous_const)⟩

def continuousRunningNorm {Ω : Type*} {T : ℝ}
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (t : Icc (0:ℝ) T) (ω : Ω) : ℝ := ‖continuousRunningPath M hc t ω‖

theorem continuousRunningNorm_continuous {Ω : Type*} {T : ℝ}
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω)) (ω : Ω) :
    Continuous (fun t=>continuousRunningNorm M hc t ω) := by
  apply Continuous.norm
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hc ω).comp (continuous_snd.min continuous_fst)

theorem continuousRunningNorm_adapted {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance:MeasurableSpace Ω))
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (ha : StronglyAdapted ℱ M) : StronglyAdapted ℱ (continuousRunningNorm M hc) := by
  intro t
  have hp : Measurable[ℱ t] (continuousRunningPath M hc t) := by
    apply (@ContinuousMap.measurable_iff_eval (Icc (0:ℝ) T) ℝ _ _ _ _ _ _ _ _
      Ω (ℱ t) (continuousRunningPath M hc t)).mpr
    intro s
    exact ((ha (min s t)).mono (ℱ.mono (min_le_right s t))).measurable
  exact (continuous_norm.measurable.comp hp).stronglyMeasurable

theorem continuousRunningNorm_monotone {Ω : Type*} {T : ℝ}
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω)) (ω : Ω) :
    Monotone (fun t=>continuousRunningNorm M hc t ω) := by
  intro s t hst
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro u
  have hh:=(continuousRunningPath M hc t ω).norm_coe_le_norm (min u s)
  simpa only [continuousRunningPath,ContinuousMap.coe_mk,
    min_eq_left ((min_le_right u s).trans hst)] using hh

theorem continuousRunningNorm_bounds {Ω : Type*} {T : ℝ}
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (t u : Icc (0:ℝ) T) (ω : Ω) :
    |M (min u t) ω|≤continuousRunningNorm M hc t ω := by
  exact (continuousRunningPath M hc t ω).norm_coe_le_norm u

theorem continuousRunningNorm_initial_le {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (R : ℝ) (hR : 0≤R) (ω : Ω) (h0 : |M ⊥ ω|≤R) :
    continuousRunningNorm M hc ⊥ ω≤R := by
  apply (ContinuousMap.norm_le _ hR).mpr
  intro s
  simpa only [continuousRunningPath,ContinuousMap.coe_mk,min_eq_right bot_le,Real.norm_eq_abs] using h0

/-- Genuine level stopping times for a continuous adapted process. No
monotonicity assumption is imposed on the process or its absolute value. -/
def continuousLevelStop {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (R : ℝ) (ω : Ω) : Icc (0:ℝ) T :=
  energyLevelStop (continuousRunningNorm M hc) R ω

theorem continuousLevelStop_isStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} [Fact ((0:ℝ)≤T)]
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance:MeasurableSpace Ω))
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (ha : StronglyAdapted ℱ M) (R : ℝ) :
    IsStoppingTime ℱ (fun ω=>(continuousLevelStop M hc R ω:WithTop (Icc (0:ℝ) T))) :=
  energyLevelStop_isStoppingTime ℱ _ (continuousRunningNorm_adapted ℱ M hc ha)
    (continuousRunningNorm_continuous M hc) (continuousRunningNorm_monotone M hc) R

/-- Continuity prevents overshoot at the first crossing, including a
crossing at the terminal time. -/
theorem continuousLevelStop_bound {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω))
    (R : ℝ) (hR : 0≤R) (ω : Ω) (h0 : |M ⊥ ω|≤R)
    (t : Icc (0:ℝ) T) : |M (min t (continuousLevelStop M hc R ω)) ω|≤R := by
  exact (continuousRunningNorm_bounds M hc _ t ω).trans
    (energyLevelStop_value_le _ (continuousRunningNorm_continuous M hc) R ω
      (continuousRunningNorm_initial_le M hc R hR ω h0))

theorem continuousLevelStop_monotone {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω)) (ω : Ω) :
    Monotone (fun R=>continuousLevelStop M hc R ω) :=
  energyLevelStop_mono_level _ ω

/-- Every continuous path is eventually left entirely unstopped by this
sequence. No moment of its supremum is needed. -/
theorem continuousLevelStop_exhausts {Ω : Type*} {T : ℝ} [Fact ((0:ℝ)≤T)]
    (M : Icc (0:ℝ) T→Ω→ℝ) (hc : ∀ω,Continuous (M · ω)) (ω : Ω) :
    ∃N:ℕ,∀n≥N,continuousLevelStop M hc (n+1:ℝ) ω=⊤ :=
  energyLevelStop_exhausts _ (continuousRunningNorm_monotone M hc) ω

end
end LSV
