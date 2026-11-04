import LSV.ActualDensityMomentTime
import LSV.Classical.PeriodicTestDescent

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- The weak temporal control now applies to the genuine density with zero
extension in time. All constants are chosen before the grid and trajectory;
the only explicit energy budget is already proved for the constructed family. -/
theorem actual_density_moment_time_control (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun t => densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) φ-
        densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ) volume ∧
      (∫ t, |densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) φ-
        densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ|) ≤ ε+h*C := by
  obtain ⟨K,hK,hBound⟩ := continuous_test_rectangle_bound g.initial.Lx g.initial.Ly φ hφ
  obtain ⟨C,hC,hControl⟩ := g.continuous_periodic_moment_time_control hg R φ hφ hpφ ε hε
  refine ⟨C+2*K,by positivity,?_⟩
  filter_upwards [hControl] with m hm
  intro N hN κ hκ hκ1 s hpen h hh
  obtain ⟨hi,hb⟩ := s.gridDensity_moment_time_translation φ hφ K h hK hh hBound
  have ht : (N:ℝ)*(g.toScalarGrid N hN).tau=g.T := g.total_grid_time N hN
  rw [ht] at hb
  change (∫ t, |densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) φ-
    densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ|) ≤
    (∫ t in Icc 0 g.T, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|)+2*h*K at hb
  have hc := hm N hN κ hκ hκ1 s hpen h hh
  refine ⟨hi,?_⟩
  nlinarith
end ClassicalPeriodicScalarCurve
end
end LSV
