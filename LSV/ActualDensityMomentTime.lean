import LSV.ZeroExtendedMomentTime

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Test bounds are derived on the actual compact rectangle, with no
spatial normalization and no bound on the joint density. -/
theorem continuous_test_rectangle_bound (Lx Ly : ℝ) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ fundamentalRectangle Lx Ly, |φ z| ≤ K := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hφ.continuousOn : ContinuousOn φ (Icc 0 Lx ×ˢ Icc 0 Ly))
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro z hz
  exact (hB z hz).trans (le_abs_self B)

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem momentInterpolant_measurable (s : g.FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ) :
    Measurable (s.momentInterpolant φ) := finiteJumpPath_measurable _ _ _

theorem gridDensity_moment_window (s : g.FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ) (t : ℝ) :
    densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ=
      zeroTimeWindow ((N:ℝ)*g.tau) (s.momentInterpolant φ) t := by
  by_cases ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)
  · rw [s.gridDensity_moment φ t ht]
    exact (Set.indicator_of_mem ht _).symm
  · rw [s.gridDensity_outside t ht]
    simp [densityTestPairing,rectIntegral,zeroTimeWindow,ht]

/-- Boundary errors are discharged for the moments of the actual zero-time
extended density, rather than silently replacing them with constant tails. -/
theorem gridDensity_moment_time_translation (s : g.FiniteFourierTrajectory m κ)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (K h : ℝ) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hbound : ∀ z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly, |φ z| ≤ K) :
    Integrable (fun t => densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) φ-
      densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ) volume ∧
    (∫ t, |densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity (t+h)) φ-
      densityTestPairing g.initial.Lx g.initial.Ly (s.gridDensity t) φ|) ≤
      (∫ t in Icc 0 ((N:ℝ)*g.tau), |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|)+2*h*K := by
  have hb : ∀ t, |s.momentInterpolant φ t| ≤ K := s.momentInterpolant_uniform_bound φ hφ K hbound
  have hT : 0 ≤ (N:ℝ)*g.tau := mul_nonneg (Nat.cast_nonneg _) g.positive_tau.le
  have hi := zeroTimeWindow_translation ((N:ℝ)*g.tau) h K hT hh hK (s.momentInterpolant φ)
    (s.momentInterpolant_measurable φ) hb (s.momentInterpolant_time_translation φ h hh).1
  simp_rw [s.gridDensity_moment_window]
  exact hi
end PeriodicScalarGrid.FiniteFourierTrajectory

namespace SmoothPeriodicScalarCurve

/-- The weak temporal control now applies to the genuine density with zero
extension in time. All constants are chosen before the grid and trajectory;
the only explicit energy budget is already proved for the constructed family. -/
theorem actual_density_moment_time_control (g : SmoothPeriodicScalarCurve)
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
end SmoothPeriodicScalarCurve
end
end LSV
