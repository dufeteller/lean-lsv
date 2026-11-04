import LSV.ActualDensityUniformFamily
import LSV.Classical.ActualDensityMomentTime

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- A single genuinely constructed finite family carries the actual
space-time densities, their L1 masses, spatial translations, and the H4
budget used by actual_density_moment_time_control. The family is constructed
from the same finite equations, not postulated as compactness data. -/
theorem actual_density_uniform_family (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ ∀ N (hN : 0 < N) m κ,
      0 < κ → κ ≤ 1 → ∃ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R ∧
      Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridDensity w.1 w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ), |s.gridDensity w.1 w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=g.T ∧
      ∀ h : ℝ × ℝ,
        Integrable (fun w => |s.gridSpatialDifference h w|)
          (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
        (∫ w, |s.gridSpatialDifference h w|
          ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))^2 ≤
          2*g.T*B*(|h.1|+|h.2|)^2 := by
  obtain ⟨G,B,hG,hB,hExists⟩ := g.finite_fourier_trajectories_spatial_control hg
  let R := |g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G|
  refine ⟨B,R,hB,abs_nonneg _,?_⟩
  intro N hN m κ hκ _
  obtain ⟨s,_,he,hF,_,_⟩ := hExists N hN m κ hκ
  have hgap : 0 ≤ 1-g.rhoStar := (sub_pos.mpr g.rhoStar_lt_one).le
  have hD : 0 ≤ ∑ i : Fin N, g.tau N*(1-g.rhoStar)*(s.D i.succ).dissipation/8 := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (mul_nonneg (g.tau_positive N hN).le hgap)
      (s.D i.succ).dissipation_nonnegative) (by norm_num)
  have hR : g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G ≤ R := le_abs_self _
  have hpen : (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
      (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R := by linarith
  have hmass := s.gridDensity_space_time_L1
  change (∫ w : ℝ × (ℝ × ℝ), |s.gridDensity w.1 w.2|
    ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=(N:ℝ)*g.tau N at hmass
  rw [g.total_grid_time N hN] at hmass
  refine ⟨s,hpen,s.gridDensity_space_time_integrable,hmass,?_⟩
  intro h
  exact ⟨s.gridSpatialDifference_abs_integrable h,
    s.gridDensity_spatial_translation_bound g.T B (g.total_grid_time N hN) hF h⟩
end ClassicalPeriodicScalarCurve
end
end LSV
