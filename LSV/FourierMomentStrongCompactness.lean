import LSV.FiniteJumpL1Compactness

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem totallyBounded_range_of_eventually_mem {E : Type*} [PseudoMetricSpace E]
    (u : ℕ → E) (K : Set E) (hK : TotallyBounded K) (hu : ∀ᶠ n in atTop, u n ∈ K) :
    TotallyBounded (Set.range u) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have hp : (u '' Set.Iio N).Finite := (Set.finite_Iio N).image u
  apply (hp.totallyBounded.union hK).subset
  rintro x ⟨n,rfl⟩
  by_cases hn : n < N
  · exact Or.inl ⟨n,hn,rfl⟩
  · exact Or.inr (hN n (le_of_not_gt hn))

theorem realFourierMode_abs_le_one (Lx Ly : ℝ) (nx ny : ℤ) (sine : Bool) (z : ℝ × ℝ) :
    |realFourierMode Lx Ly nx ny sine z| ≤ 1 := by
  cases sine with
  | false => exact Real.abs_cos_le_one _
  | true => exact Real.abs_sin_le_one _

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The variation bound is obtained from the finite equations for factor
modes and the prescribed scalar marginal for the zero factor frequency. -/
theorem fourier_moment_variation_eventually (hg : g.SmoothFactorTimeProfile)
    (nx ny : ℤ) (sine : Bool) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ n in atTop,
      (S.trajectory n).momentVariation (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) ≤ V := by
  by_cases hny : ny=0
  · subst ny
    let β : ℝ → ℝ := fun x => realFourierMode g.initial.Lx g.initial.Ly nx 0 sine (x,0)
    have hβ : ContDiff ℝ ∞ β := (realFourierMode_smooth _ _ nx 0 sine).comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨C,hC,hcontrol⟩ := g.trajectory_scalar_variation_uniform β hβ
    refine ⟨g.T*C,mul_nonneg g.positive_T.le hC,Filter.Eventually.of_forall ?_⟩
    intro n
    have hh := hcontrol (n+1) (Nat.succ_pos n) n (diagonalPenalty n) (S.trajectory n)
    rw [realFourierMode_scalar g.initial.Lx g.initial.Ly nx sine]
    exact hh
  · let φ : periodicEntropySubmodule g.initial.Lx g.initial.Ly :=
      ⟨realFourierMode g.initial.Lx g.initial.Ly nx ny sine,
        realFourierMode_profile _ _ g.initial.hLx g.initial.hLy nx ny hny sine⟩
    obtain ⟨Q,hQ,hVar⟩ := g.finite_moment_variation_uniform hg
    obtain ⟨M,hM,hV⟩ := hVar φ φ.2.1 φ.2.2.1
    let V := g.T*(M*Q)+g.T*h4Energy g.initial.Lx g.initial.Ly φ*|S.R|+1
    have hV0 : 0 ≤ V := by
      have hT := g.positive_T.le
      have hE := h4Energy_nonnegative g.initial.Lx g.initial.Ly (φ : ℝ × ℝ → ℝ)
      dsimp [V]; positivity
    refine ⟨V,hV0,?_⟩
    filter_upwards [realFourierMode_eventually_mem g.initial.Lx g.initial.Ly nx ny hny sine] with n hn
    exact hV (n+1) (Nat.succ_pos n) n (diagonalPenalty n) (diagonalPenalty_positive n).le
      (diagonalPenalty_le_one n) (S.trajectory n) hn S.R (S.penalty_budget n)

def fourierMomentL1 (n : ℕ) (nx ny : ℤ) (sine : Bool) : Lp ℝ 1 (compactTimeMeasure g.T) :=
  (finiteJumpPath_interval_integrable g.T
    (densityTestPairing g.initial.Lx g.initial.Ly ((S.trajectory n).D 0).p
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine))
    (fun i : Fin (n+1) => (i.val:ℝ)*g.tau (n+1))
    (fun i => densityTestPairing g.initial.Lx g.initial.Ly ((S.trajectory n).D i.succ).p
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine)-
      densityTestPairing g.initial.Lx g.initial.Ly ((S.trajectory n).D i.castSucc).p
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine))).toL1
    ((S.trajectory n).momentInterpolant (realFourierMode g.initial.Lx g.initial.Ly nx ny sine))

/-- Each true Fourier-moment sequence is precompact in strong L1 in time.
This is derived from the solved finite systems, not assumed as input. -/
theorem fourier_moment_L1_totallyBounded (hg : g.SmoothFactorTimeProfile)
    (nx ny : ℤ) (sine : Bool) :
    TotallyBounded (Set.range (fun n => S.fourierMomentL1 n nx ny sine)) := by
  obtain ⟨V,hV,hbound⟩ := S.fourier_moment_variation_eventually hg nx ny sine
  let W := V+1
  have hW : 0 ≤ W := by dsimp [W]; linarith
  apply totallyBounded_range_of_eventually_mem _ _ (finiteJumpPath_L1_totallyBounded g.T W hW)
  filter_upwards [hbound] with n hn
  let φ := realFourierMode g.initial.Lx g.initial.Ly nx ny sine
  let s := S.trajectory n
  refine ⟨n+1,densityTestPairing g.initial.Lx g.initial.Ly (s.D 0).p φ,
    (fun i : Fin (n+1) => (i.val:ℝ)*g.tau (n+1)),
    (fun i => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
      densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ),?_,?_,?_,rfl⟩
  · intro i
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (g.tau_positive (n+1) (Nat.succ_pos n)).le
    · have hi : (i.val:ℝ) ≤ (n+1:ℕ) := Nat.cast_le.mpr (Nat.le_of_lt i.isLt)
      have hh := mul_le_mul_of_nonneg_right hi (g.tau_positive (n+1) (Nat.succ_pos n)).le
      rw [g.total_grid_time (n+1) (Nat.succ_pos n)] at hh
      exact hh
  · have hh := densityTestPairing_uniform_bound g.initial.Lx g.initial.Ly (s.D 0).p φ
      (s.D 0).sp.continuous (realFourierMode_smooth _ _ nx ny sine).continuous
      (fun z => (s.D 0).pp z |>.le) (s.mass 0) 1
      (fun z _ => realFourierMode_abs_le_one _ _ nx ny sine z)
    exact hh.trans (by dsimp [W]; linarith)
  · change s.momentVariation φ ≤ W
    exact hn.trans (by dsimp [W]; linarith)
end SelectedFiniteDensitySequence
end
end LSV
