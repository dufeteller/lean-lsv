import LSV.SelectedMomentPointwiseModulus

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A finite linear combination preserves pointwise asymptotic equicontinuity,
with an explicitly constructed common defect tending to zero. -/
theorem finite_weighted_pointwise_modulus {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (f : ι → ℕ → ℝ → ℝ)
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, u ≤ v → |f i n v-f i n u| ≤ C*(v-u)+e n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, u ≤ v →
        |(∑ i ∈ I, c i*f i n v)-(∑ i ∈ I, c i*f i n u)| ≤ C*(v-u)+e n := by
  classical
  choose C hC e he hz hm using h
  refine ⟨∑ i ∈ I, |c i| *C i,Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hC i)),
    fun n => ∑ i ∈ I, |c i| *e i n,?_,?_,?_⟩
  · intro n
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (he i n))
  · have hh := tendsto_finsetSum I (fun i _ => (hz i).const_mul |c i|)
    simpa only [mul_zero,Finset.sum_const_zero] using hh
  · have hAll := (Filter.eventually_all_finset I).mpr (fun i _ => hm i)
    filter_upwards [hAll] with n hn
    intro u v huv
    have hid : (∑ i ∈ I, c i*f i n v)-(∑ i ∈ I, c i*f i n u) =
        ∑ i ∈ I, c i*(f i n v-f i n u) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hid]
    have h1 := Finset.abs_sum_le_sum_abs (s := I) (f := fun i => c i*(f i n v-f i n u))
    have h2 : (∑ i ∈ I, |c i*(f i n v-f i n u)|) ≤
        ∑ i ∈ I, |c i| *(C i*(v-u)+e i n) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hn i hi u v huv) (abs_nonneg _)
    have h3 : (∑ i ∈ I, |c i| *(C i*(v-u)+e i n)) =
        (∑ i ∈ I, |c i| *C i)*(v-u)+(∑ i ∈ I, |c i| *e i n) := by
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact h1.trans (h2.trans_eq h3)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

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

end SelectedFiniteDensitySequence
end
end LSV
