import LSV.ContinuousMomentPointwiseModulus
import LSV.Classical.SelectedMomentPointwiseModulus

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem actual_fourier_polynomial_pointwise_modulus (hg : g.SmoothFactorTimeProfile)
    (a : (Fin 2 → ℤ) →₀ ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, u ≤ v →
        |(S.trajectory n).momentInterpolant (realFourierPolynomial g.initial.Lx g.initial.Ly a) v-
          (S.trajectory n).momentInterpolant (realFourierPolynomial g.initial.Lx g.initial.Ly a) u| ≤
            C*(v-u)+e n := by
  let I := a.support.product (Finset.univ : Finset Bool)
  let c := fun i : (Fin 2 → ℤ) × Bool => if i.2 then -(a i.1).im else (a i.1).re
  let φ := fun i : (Fin 2 → ℤ) × Bool => realFourierMode g.initial.Lx g.initial.Ly (i.1 0) (i.1 1) i.2
  have h n t : (S.trajectory n).momentInterpolant (realFourierPolynomial g.initial.Lx g.initial.Ly a) t =
      ∑ i ∈ I, c i*(S.trajectory n).momentInterpolant (φ i) t := by
    change (S.trajectory n).momentInterpolant (fun z => ∑ i ∈ I, c i*φ i z) t = _
    have hh := (S.trajectory n).momentInterpolant_finset_sum I (fun i z => c i*φ i z)
      (fun i => (realFourierMode_smooth g.initial.Lx g.initial.Ly (i.1 0) (i.1 1) i.2).continuous.const_mul (c i)) t
    simpa only [PeriodicScalarGrid.FiniteFourierTrajectory.momentInterpolant_const_mul] using hh
  obtain ⟨C,hC,e,he,hz,hm⟩ := finite_weighted_pointwise_modulus I c
    (fun i n t => (S.trajectory n).momentInterpolant (φ i) t)
    (fun i => S.actual_fourier_moment_pointwise_modulus hg (i.1 0) (i.1 1) i.2)
  refine ⟨C,hC,e,he,hz,?_⟩
  filter_upwards [hm] with n hn
  intro u v huv
  rw [h n v,h n u]
  exact hn u v huv

/-- Pointwise asymptotic equicontinuity for EVERY continuous periodic spatial
test, uniform in the two real times. This is stronger than the previously
proved L1-in-time translation bound and keeps the same selected trajectories. -/
theorem actual_continuous_moment_pointwise_modulus (hg : g.SmoothFactorTimeProfile)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, |v-u| ≤ δ →
      |(S.trajectory n).momentInterpolant φ v-(S.trajectory n).momentInterpolant φ u| ≤ ε := by
  obtain ⟨a,ha⟩ := periodic_test_real_polynomial_dense g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy φ hφ hp (ε/8) (by positivity)
  let P := realFourierPolynomial g.initial.Lx g.initial.Ly a
  have hP : Continuous P := (realFourierPolynomial_smooth _ _ a).continuous
  obtain ⟨C,hC,e,he,hz,hm⟩ := S.actual_fourier_polynomial_pointwise_modulus hg a
  let δ := ε/(4*(C+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδEq : δ*(4*(C+1))=ε := div_mul_cancel₀ ε (by positivity)
  have hsmall : C*δ < ε/4 := by nlinarith
  have heSmall : ∀ᶠ n : ℕ in atTop, e n ≤ ε/4 := hz.eventually (eventually_le_nhds (by positivity))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm,heSmall] with n hn hen
  have hApprox t : |(S.trajectory n).momentInterpolant φ t-(S.trajectory n).momentInterpolant P t| ≤ ε/8 := by
    apply (S.trajectory n).momentInterpolant_uniform_approximation φ P hφ hP (ε/8)
    intro z _
    rw [abs_sub_comm]
    exact (ha z).le
  have hOrdered (u v : ℝ) (huv : u ≤ v) (hclose : |v-u| ≤ δ) :
      |(S.trajectory n).momentInterpolant φ v-(S.trajectory n).momentInterpolant φ u| ≤ ε := by
    have htime := mul_le_mul_of_nonneg_left ((le_abs_self (v-u)).trans hclose) hC
    have hb := hn u v huv
    have h1 := abs_sub_le ((S.trajectory n).momentInterpolant φ v)
      ((S.trajectory n).momentInterpolant P v) ((S.trajectory n).momentInterpolant φ u)
    have h2 := abs_sub_le ((S.trajectory n).momentInterpolant P v)
      ((S.trajectory n).momentInterpolant P u) ((S.trajectory n).momentInterpolant φ u)
    rw [abs_sub_comm ((S.trajectory n).momentInterpolant P u) ((S.trajectory n).momentInterpolant φ u)] at h2
    have hv := hApprox v
    have hu := hApprox u
    change |(S.trajectory n).momentInterpolant P v-(S.trajectory n).momentInterpolant P u| ≤ C*(v-u)+e n at hb
    linarith
  intro u v hclose
  rcases le_total u v with huv | hvu
  · exact hOrdered u v huv hclose
  · rw [abs_sub_comm]
    exact hOrdered v u hvu ((abs_sub_comm u v).trans_le hclose)
/-- Uniform initial moment control of the actual approximate laws for every
continuous periodic test. This is not yet a statement about an unconstructed
narrowly continuous limiting probability curve. -/
theorem actual_continuous_moment_initial_control (hg : g.SmoothFactorTimeProfile)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ δ →
      |(S.trajectory n).momentInterpolant φ t-
        densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ| ≤ ε := by
  obtain ⟨δ,hδ,hm⟩ := S.actual_continuous_moment_pointwise_modulus hg φ hφ hp ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm] with n hn
  intro t ht
  have hh := hn 0 t (by simpa only [sub_zero] using ht)
  have h0 : (S.trajectory n).momentInterpolant φ 0 =
      densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ :=
    (S.trajectory n).momentInterpolant_initial φ
  rw [h0] at hh
  exact hh

end ClassicalSelectedFiniteDensitySequence
end
end LSV
