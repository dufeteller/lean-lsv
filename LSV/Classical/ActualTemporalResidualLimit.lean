import LSV.ActualTemporalResidualLimit
import LSV.Classical.ActualTemporalPenaltyLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def temporalGenerator (n : ℕ) (φ : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i =>
    rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => φ (x,y)*((S.trajectory n).D i.succ).operator (x,y))) t

def leftGeneratorPairing (n : ℕ) (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin (n+1), g.tau (n+1)*β ((i.val:ℝ)*g.tau (n+1))*
    rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => φ (x,y)*((S.trajectory n).D i.succ).operator (x,y))

/-- Temporal sampling consistency for the ACTUAL generator moments. Its
uniform bound is derived from the model envelopes and exact calibration. -/
theorem actual_generator_time_quadrature_tendsto (hg : g.SmoothFactorTimeProfile)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (β : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) :
    Tendsto (fun n => (∫ t, β t * S.temporalGenerator n φ t) -
      S.leftGeneratorPairing n β φ) atTop (𝓝 0) := by
  obtain ⟨Q,hQ,hgen⟩ := g.trajectory_operator_uniform_bound hg
  obtain ⟨M,hM,hTest⟩ := g.initial.exists_test_derivative_bound φ hφ
  have hb n : |(∫ t, β t * S.temporalGenerator n φ t)-S.leftGeneratorPairing n β φ| ≤
      g.T*(K:ℝ)*g.tau (n+1)*(M*Q) := by
    have hh := finiteCellStep_left_quadrature_bound (g.tau (n+1))
      (g.tau_positive _ (Nat.succ_pos n)).le
      (fun i => rectIntegral g.initial.Lx g.initial.Ly
        (fun x y => φ (x,y)*((S.trajectory n).D i.succ).operator (x,y))) (M*Q)
      (hgen (n+1) (Nat.succ_pos n) n (diagonalPenalty n) (S.trajectory n)
        φ M hφ hpφ hM hTest) β K hβ
    rw [g.total_grid_time (n+1) (Nat.succ_pos n)] at hh
    exact hh
  apply squeeze_zero_norm' (Filter.Eventually.of_forall (fun n => by
    simpa only [Real.norm_eq_abs] using hb n))
  simpa only [mul_zero,zero_mul] using
    (((time_mesh_tendsto (g := g)).const_mul (g.T*(K:ℝ))).mul_const (M*Q))

def temporalWeakResidual (n : ℕ) (β β' : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ t, β' t * finiteCellStep (g.tau (n+1))
    (fun i => densityTestPairing g.initial.Lx g.initial.Ly ((S.trajectory n).D i.succ).p φ) t) +
  (∫ t, β t * S.temporalGenerator n φ t) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ

/-- Vanishing temporal weak residual, with initial density, for every fixed
spatial test eventually present in the solved Fourier spaces. This does NOT
assert the limiting PDE for all smooth tests: extension of the test class
and identification of both limiting time integrals remain separate steps. -/
theorem actual_temporal_weak_residual_tendsto (hg : g.SmoothFactorTimeProfile)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (hspan : ∀ᶠ n : ℕ in atTop, φ ∈ finiteEntropySpan
      ((g.toScalarGrid (n+1) (Nat.succ_pos n)).generators n))
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T = 0) :
    Tendsto (fun n => S.temporalWeakResidual n β β' φ) atTop (𝓝 0) := by
  have hp := S.actual_temporal_penalty_tendsto β hβ.continuous φ hφ
  have hq := S.actual_generator_time_quadrature_tendsto hg φ hφ hpφ β K hβ
  have he : (fun n => S.temporalWeakResidual n β β' φ) =ᶠ[atTop]
      fun n => S.temporalPenalty n β φ +
        ((∫ t, β t * S.temporalGenerator n φ t)-S.leftGeneratorPairing n β φ) := by
    filter_upwards [hspan] with n hn
    have hh := (S.trajectory n).time_equation_on_span φ hn β β' hβ' hderiv
    change (∫ t, β' t * finiteCellStep (g.tau (n+1))
      (fun i => densityTestPairing g.initial.Lx g.initial.Ly ((S.trajectory n).D i.succ).p φ) t) +
      S.leftGeneratorPairing n β φ +
      β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ -
      β (((n+1:ℕ):ℝ)*g.tau (n+1)) *
        densityTestPairing g.initial.Lx g.initial.Ly
          ((S.trajectory n).D (Fin.last (n+1))).p φ = S.temporalPenalty n β φ at hh
    rw [g.total_grid_time _ (Nat.succ_pos n), hterminal, zero_mul, sub_zero] at hh
    unfold temporalWeakResidual
    linarith
  apply Tendsto.congr' he.symm
  simpa only [zero_add] using hp.add hq

/-- Non-scalar real Fourier tests satisfy the temporal weak residual limit
without an abstract test-exhaustion hypothesis. Membership is proved by
exhaustion of the very generators used by the solved systems. -/
theorem actual_fourier_temporal_residual_tendsto (hg : g.SmoothFactorTimeProfile)
    (nx ny : ℤ) (hny : ny ≠ 0) (sine : Bool)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T = 0) :
    Tendsto (fun n => S.temporalWeakResidual n β β'
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine)) atTop (𝓝 0) := by
  have hp := realFourierMode_profile g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy nx ny hny sine
  apply S.actual_temporal_weak_residual_tendsto hg _ hp.1 hp.2.1
    (realFourierMode_eventually_mem g.initial.Lx g.initial.Ly nx ny hny sine)
    β β' K hβ hβ' hderiv hterminal

end ClassicalSelectedFiniteDensitySequence
end
end LSV
