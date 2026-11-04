import LSV.FourierFilterTimeControl
import LSV.Classical.FiniteRankDensityTime

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- The strong space-time temporal estimate is instantiated for convolution
with the actual Fourier polynomial. Its finite-rank representation is a
proved identity, not an assumption on the unknown density. -/
theorem fourier_filter_time_control (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun w : ℝ × (ℝ × ℝ) =>
        fourierSpatialFilter g.initial.Lx g.initial.Ly a (s.gridDensity (w.1+h)) w.2-
        fourierSpatialFilter g.initial.Lx g.initial.Ly a (s.gridDensity w.1) w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ),
        |fourierSpatialFilter g.initial.Lx g.initial.Ly a (s.gridDensity (w.1+h)) w.2-
        fourierSpatialFilter g.initial.Lx g.initial.Ly a (s.gridDensity w.1) w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε+h*C := by
  obtain ⟨C,hC,hControl⟩ := g.finite_rank_density_time_control hg R
    (a.support.product (Finset.univ : Finset Bool))
    (fourierFilterTests g.initial.Lx g.initial.Ly)
    (fourierFilterOutputs g.initial.Lx g.initial.Ly a)
    (fourierFilterTests_continuous _ _)
    (fourierFilterOutputs_continuous _ _ a)
    (fourierFilterTests_periodic _ _ g.initial.hLx g.initial.hLy) ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hControl] with m hm
  intro N hN κ hκ hκ1 s hpen h hh
  have he (t : ℝ) (z : ℝ × ℝ) := fourierSpatialFilter_finiteRank g.initial.Lx g.initial.Ly a
    (s.gridDensity t) (s.gridDensity_smooth_slice t).continuous z
  simp_rw [he]
  exact hm N hN κ hκ hκ1 s hpen h hh
end ClassicalPeriodicScalarCurve
end
end LSV
