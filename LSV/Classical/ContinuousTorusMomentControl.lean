import LSV.ContinuousTorusMomentControl
import LSV.Classical.FourierPolynomialTimeControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- All continuous real torus tests now have uniform integral temporal
continuity, from Fourier approximation and the exact probability marginal.
The small additive error is chosen before the cutoff/grid/trajectory. This
is a weak-test time estimate, not strong density compactness. -/
theorem continuous_torus_moment_time_control (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (f : C(UnitAddTorus (Fin 2),ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      (∫ t in Icc 0 g.T,
        |s.momentInterpolant (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) (t+h)-
         s.momentInterpolant (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t|) ≤ ε+h*C := by
  let δ := ε/(2*g.T)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) g.positive_T)
  obtain ⟨a,ha⟩ := torus_test_real_polynomial_dense g.initial.Lx g.initial.Ly f δ hδ
  let φ : ℝ × ℝ → ℝ := fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)
  let ψ := realFourierPolynomial g.initial.Lx g.initial.Ly a
  have hφ : Continuous φ := f.continuous.comp (normalizedTorusPoint_continuous _ _)
  have hψ : Continuous ψ := (realFourierPolynomial_smooth _ _ a).continuous
  have happrox : ∀ z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly, |φ z-ψ z| ≤ δ := by
    intro z _
    have hb := ha z
    rw [← realFourierPolynomial_expand] at hb
    exact (by simpa only [abs_sub_comm] using hb.le)
  let J := a.support.product (Finset.univ : Finset Bool)
  obtain ⟨C,hC,hControl⟩ := g.fourier_polynomial_time_control hg R J
    (fun i => i.1 0) (fun i => i.1 1) (fun i => i.2)
    (fun i => if i.2 then -(a i.1).im else (a i.1).re)
  refine ⟨C,hC,?_⟩
  filter_upwards [hControl] with m hm
  intro N hN κ hκ hκ1 s hpen h hh
  have htime := (hm N hN κ hκ hκ1 s hpen h hh).2
  change (∫ t, |s.momentInterpolant ψ (t+h)-s.momentInterpolant ψ t|) ≤ h*C at htime
  have hb := s.momentInterpolant_time_approximation φ ψ hφ hψ δ g.T h C
    g.positive_T.le hh happrox htime
  have he : 2*δ*g.T=ε := by
    dsimp [δ]
    field_simp [ne_of_gt g.positive_T]
  rw [he] at hb
  exact hb
end ClassicalPeriodicScalarCurve
end
end LSV
