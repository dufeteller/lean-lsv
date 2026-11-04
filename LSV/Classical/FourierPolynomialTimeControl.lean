import LSV.FourierPolynomialTimeControl
import LSV.Classical.AllFourierMomentControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Uniform actual time translations for every fixed real trigonometric
polynomial, including all scalar modes. One cutoff threshold handles all
its frequencies at once, with no change to the constructed trajectories. -/
theorem fourier_polynomial_time_control (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) {ι : Type*} (I : Finset ι)
    (nx ny : ι → ℤ) (sine : ι → Bool) (c : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun t =>
        s.momentInterpolant (fun z => ∑ i ∈ I, c i*realFourierMode g.initial.Lx g.initial.Ly (nx i) (ny i) (sine i) z) (t+h)-
        s.momentInterpolant (fun z => ∑ i ∈ I, c i*realFourierMode g.initial.Lx g.initial.Ly (nx i) (ny i) (sine i) z) t) volume ∧
      (∫ t, |s.momentInterpolant (fun z => ∑ i ∈ I, c i*realFourierMode g.initial.Lx g.initial.Ly (nx i) (ny i) (sine i) z) (t+h)-
        s.momentInterpolant (fun z => ∑ i ∈ I, c i*realFourierMode g.initial.Lx g.initial.Ly (nx i) (ny i) (sine i) z) t|) ≤ h*C := by
  classical
  let φ := fun i => realFourierMode g.initial.Lx g.initial.Ly (nx i) (ny i) (sine i)
  have hall (i : ι) := g.all_fourier_moment_time_control hg R (nx i) (ny i) (sine i)
  choose C hC hControl using hall
  refine ⟨∑ i ∈ I, |c i| *C i,Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hC i)),?_⟩
  have hAll : ∀ᶠ m : ℕ in atTop, ∀ i ∈ I,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ j : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c j))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun t => s.momentInterpolant (φ i) (t+h)-s.momentInterpolant (φ i) t) volume ∧
      (∫ t, |s.momentInterpolant (φ i) (t+h)-s.momentInterpolant (φ i) t|) ≤ h*C i :=
    (Filter.eventually_all_finset I).mpr (fun i _ => hControl i)
  filter_upwards [hAll] with m hm
  intro N hN κ hκ hκ1 s hpen h hh
  have hc (i : ι) (hii : i ∈ I) := hm i hii N hN κ hκ hκ1 s hpen h hh
  have hcont (i : ι) : Continuous (fun z => c i*φ i z) :=
    continuous_const.mul (realFourierMode_smooth _ _ _ _ _).continuous
  have he (t : ℝ) :
      s.momentInterpolant (fun z => ∑ i ∈ I, c i*φ i z) (t+h)-
        s.momentInterpolant (fun z => ∑ i ∈ I, c i*φ i z) t=
      ∑ i ∈ I, c i*(s.momentInterpolant (φ i) (t+h)-s.momentInterpolant (φ i) t) := by
    rw [s.momentInterpolant_finset_sum I _ hcont (t+h),s.momentInterpolant_finset_sum I _ hcont t]
    simp_rw [s.momentInterpolant_const_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hresult := finite_sum_L1_bound I
    (fun i t => s.momentInterpolant (φ i) (t+h)-s.momentInterpolant (φ i) t)
    c C h (fun i hii => (hc i hii).1) (fun i hii => (hc i hii).2)
  dsimp only [φ] at he hresult
  simp_rw [he]
  exact hresult
end ClassicalPeriodicScalarCurve
end
end LSV
