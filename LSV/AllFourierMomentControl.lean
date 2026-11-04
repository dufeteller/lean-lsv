import LSV.ScalarMomentTimeControl

open MeasureTheory Set Filter
open scoped ContDiff BigOperators
namespace LSV
noncomputable section

/-- Smoothness also includes scalar modes, which are deliberately absent
from the zero-factor-mean finite equations. -/
theorem realFourierMode_smooth (Lx Ly : ℝ) (nx ny : ℤ) (sine : Bool) :
    ContDiff ℝ ∞ (realFourierMode Lx Ly nx ny sine) := by
  cases sine with
  | false => exact (realFourierPhase_smooth Lx Ly nx ny).cos
  | true => exact (realFourierPhase_smooth Lx Ly nx ny).sin

theorem realFourierMode_scalar (Lx Ly : ℝ) (nx : ℤ) (sine : Bool) :
    realFourierMode Lx Ly nx 0 sine=
      (fun z => realFourierMode Lx Ly nx 0 sine (z.1,0)) := by
  funext z
  simp only [realFourierMode,realFourierPhase,Int.cast_zero,zero_mul,zero_div,add_zero]

namespace SmoothPeriodicScalarCurve

/-- All real Fourier modes have actual L1 time-translation control on the
same finite trajectories. Non-scalar tests enter the genuine finite spaces
eventually; scalar tests use the prescribed marginal. The only joint budget
is the actual H4 penalty energy, already derived for the constructed family.
No density compactness, Fourier density, or vanishing residual is an input. -/
theorem all_fourier_moment_time_control (g : SmoothPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (nx ny : ℤ) (sine : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun t => s.momentInterpolant
        (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) (t+h)-
        s.momentInterpolant (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) t) volume ∧
      (∫ t, |s.momentInterpolant (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) (t+h)-
        s.momentInterpolant (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) t|) ≤ h*C := by
  by_cases hny : ny=0
  · subst ny
    let β : ℝ → ℝ := fun x => realFourierMode g.initial.Lx g.initial.Ly nx 0 sine (x,0)
    have hβ : ContDiff ℝ ∞ β :=
      (realFourierMode_smooth _ _ nx 0 sine).comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨C,hC,hControl⟩ := g.trajectory_scalar_time_translation_uniform β hβ
    refine ⟨g.T*C,mul_nonneg g.positive_T.le hC,Filter.Eventually.of_forall ?_⟩
    intro m N hN κ _ _ s _ h hh
    have he : realFourierMode g.initial.Lx g.initial.Ly nx 0 sine=(fun z => β z.1) :=
      realFourierMode_scalar _ _ nx sine
    rw [he]
    exact hControl N hN m κ s h hh
  · let φ : periodicEntropySubmodule g.initial.Lx g.initial.Ly :=
      ⟨realFourierMode g.initial.Lx g.initial.Ly nx ny sine,
        realFourierMode_profile _ _ g.initial.hLx g.initial.hLy nx ny hny sine⟩
    obtain ⟨Q,hQ,hVar⟩ := g.finite_moment_variation_uniform hg
    obtain ⟨M,hM,hV⟩ := hVar φ φ.2.1 φ.2.2.1
    let C := g.T*(M*Q)+g.T*h4Energy g.initial.Lx g.initial.Ly φ*|R|+1
    have hC : 0 ≤ C := by
      have hT := g.positive_T
      have hE := h4Energy_nonnegative g.initial.Lx g.initial.Ly (φ : ℝ × ℝ → ℝ)
      dsimp [C]
      positivity
    refine ⟨C,hC,?_⟩
    filter_upwards [realFourierMode_eventually_mem g.initial.Lx g.initial.Ly nx ny hny sine] with m hm
    intro N hN κ hκ hκ1 s hpen h hh
    have hspan : (φ : ℝ × ℝ → ℝ) ∈ finiteEntropySpan ((g.toScalarGrid N hN).generators m) := hm
    have hv := hV N hN m κ hκ hκ1 s hspan R hpen
    obtain ⟨hi,hb⟩ := s.momentInterpolant_time_translation φ h hh
    exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left hv hh)⟩
end SmoothPeriodicScalarCurve
end
end LSV
