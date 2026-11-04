import LSV.PeriodicTestDescent
import LSV.Classical.ContinuousTorusMomentControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- The temporal weak-test estimate for every original continuous periodic
lift, without assuming Fourier approximation or a density limit. -/
theorem continuous_periodic_moment_time_control (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      (∫ t in Icc 0 g.T, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|) ≤ ε+h*C := by
  obtain ⟨f,hf⟩ := periodic_test_descends _ _ g.initial.hLx g.initial.hLy φ hφ hpφ
  have he : (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z))=φ := funext hf
  have hh := g.continuous_torus_moment_time_control hg R f ε hε
  rw [he] at hh
  exact hh

/-- A genuine small-time modulus for each continuous periodic test, uniform
in the actual time grid and penalty and eventually in the Fourier cutoff. -/
theorem continuous_periodic_moment_time_modulus (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      (∫ t in Icc 0 g.T, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|) ≤ ε := by
  obtain ⟨C,hC,hControl⟩ := g.continuous_periodic_moment_time_control hg R φ hφ hpφ (ε/2) (half_pos hε)
  let δ := ε/(2*(C+1))
  have hc : 0 < 2*(C+1) := by linarith
  have hδ : 0 < δ := div_pos hε hc
  have he : δ*(2*(C+1))=ε := div_mul_cancel₀ ε (ne_of_gt hc)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hControl] with m hm
  intro N hN κ hκ hκ1 s hpen h hh hsmall
  have hb := hm N hN κ hκ hκ1 s hpen h hh
  have hmul := mul_le_mul_of_nonneg_right hsmall hC
  nlinarith
end ClassicalPeriodicScalarCurve
end
end LSV
