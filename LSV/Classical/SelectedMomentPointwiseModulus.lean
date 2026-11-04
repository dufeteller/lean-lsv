import LSV.SelectedMomentPointwiseModulus
import LSV.Classical.PeriodicOccupationWeakExistence

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Actual Fourier moments have pointwise asymptotic equicontinuity, with an
explicit vanishing defect. The SAME selected solved sequence is used. Scalar
modes use their exact marginal equation rather than a Galerkin penalty. -/
theorem actual_fourier_moment_pointwise_modulus (hg : g.SmoothFactorTimeProfile)
    (nx ny : ℤ) (sine : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, u ≤ v →
        |(S.trajectory n).momentInterpolant (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) v-
          (S.trajectory n).momentInterpolant (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) u| ≤
            C*(v-u)+e n := by
  let φ := realFourierMode g.initial.Lx g.initial.Ly nx ny sine
  have hφ : ContDiff ℝ ∞ φ := realFourierMode_smooth _ _ nx ny sine
  have hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly := by
    cases sine with
    | false => exact realFourier_cos_periodic _ _ g.initial.hLx g.initial.hLy nx ny
    | true => exact realFourier_sin_periodic _ _ g.initial.hLx g.initial.hLy nx ny
  obtain ⟨Q,hQ,hGen⟩ := g.trajectory_operator_uniform_bound hg
  obtain ⟨M,hM,hTest⟩ := g.initial.exists_test_derivative_bound φ hφ
  let C := M*Q
  have hC : 0 ≤ C := mul_nonneg hM hQ
  have hb n := hGen (n+1) (Nat.succ_pos n) n (diagonalPenalty n) (S.trajectory n)
    φ M hφ hpφ hM hTest
  let e := fun n => C*g.tau (n+1)+(S.trajectory n).penaltyVariation φ
  have hp n : 0 ≤ (S.trajectory n).penaltyVariation φ := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (g.tau_positive _ (Nat.succ_pos n)).le
      (diagonalPenalty_positive n).le) (abs_nonneg _)
  have he n : 0 ≤ e n := add_nonneg (mul_nonneg hC (g.tau_positive _ (Nat.succ_pos n)).le) (hp n)
  have hz : Tendsto e atTop (𝓝 0) := by
    have hh := ((time_mesh_tendsto (g := g)).const_mul C).add
      (S.actual_penalty_variation_tendsto φ hφ)
    simpa only [mul_zero,zero_add] using hh
  refine ⟨C,hC,e,he,hz,?_⟩
  by_cases hny : ny=0
  · subst ny
    let χ := fun x : ℝ => realFourierMode g.initial.Lx g.initial.Ly nx 0 sine (x,0)
    have hχ : Continuous χ := (realFourierMode_smooth _ _ nx 0 sine).continuous.comp
      (continuous_id.prodMk continuous_const)
    have heφ : φ = fun z => χ z.1 := realFourierMode_scalar _ _ nx sine
    refine Filter.Eventually.of_forall ?_
    intro n u v huv
    have hgχ : ∀ i : Fin (n+1), |rectIntegral g.initial.Lx g.initial.Ly
        (fun x y => χ x*((S.trajectory n).D i.succ).operator (x,y))| ≤ C := by
      simpa only [heφ] using hb n
    have hs := (S.trajectory n).momentInterpolant_pointwise_modulus_scalar χ hχ C hC hgχ u v huv
    have hτ : (g.toScalarGrid (n+1) (Nat.succ_pos n)).tau = g.tau (n+1) := rfl
    rw [hτ] at hs
    have hs' : |(S.trajectory n).momentInterpolant φ v-(S.trajectory n).momentInterpolant φ u| ≤
        C*(v-u+g.tau (n+1)) := by simpa only [← heφ] using hs
    change |(S.trajectory n).momentInterpolant φ v-(S.trajectory n).momentInterpolant φ u| ≤ _
    dsimp [e]
    nlinarith [hp n]
  · filter_upwards [realFourierMode_eventually_mem g.initial.Lx g.initial.Ly nx ny hny sine] with n hn
    intro u v huv
    have hs := (S.trajectory n).momentInterpolant_pointwise_modulus_on_span
      (diagonalPenalty_positive n).le φ hn C hC (hb n) u v huv
    change |(S.trajectory n).momentInterpolant φ v-(S.trajectory n).momentInterpolant φ u| ≤ _
    change |(S.trajectory n).momentInterpolant φ v-(S.trajectory n).momentInterpolant φ u| ≤
      C*(v-u+g.tau (n+1))+(S.trajectory n).penaltyVariation φ at hs
    dsimp [e]
    nlinarith
end ClassicalSelectedFiniteDensitySequence
end
end LSV
