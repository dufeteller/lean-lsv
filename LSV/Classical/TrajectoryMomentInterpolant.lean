import LSV.TrajectoryMomentInterpolant
import LSV.Classical.FiniteMomentVariation

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- One constructed trajectory carries spatial control AND temporal
translation bounds for all available finite Fourier tests simultaneously.
The time constants are chosen before N,m,kappa and before the trajectory.
This does not yet assert strong density compactness or a nonlinear PDE limit. -/
theorem finite_fourier_trajectories_space_and_moment_time_control
    (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ (G B : ℝ) (C : periodicEntropySubmodule g.initial.Lx g.initial.Ly → ℝ),
      0 ≤ G ∧ 0 ≤ B ∧ (∀ φ, 0 ≤ C φ) ∧ ∀ N (hN : 0 < N) m κ,
      0 < κ → κ ≤ 1 → ∃ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
        (∀ k, (s.D k).conditionalEntropy ≤ g.initial.conditionalEntropy+g.T*G) ∧
        (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
          (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i)))+
        (∑ i : Fin N, g.tau N*(1-g.rhoStar)*(s.D i.succ).dissipation/8) ≤
          g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G ∧
        (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B ∧
        (∑ i : Fin N, g.tau N*(s.D i.succ).gradientL1^2) ≤ 2*B ∧
        (∀ h : ℝ × ℝ, (∑ i : Fin N, g.tau N*(s.D i.succ).spatialTranslationL1 h)^2 ≤
          2*g.T*B*(|h.1|+|h.2|)^2) ∧
        ∀ φ : periodicEntropySubmodule g.initial.Lx g.initial.Ly,
          (φ : ℝ × ℝ → ℝ) ∈ finiteEntropySpan ((g.toScalarGrid N hN).generators m) →
          ∀ h : ℝ, 0 ≤ h →
            Integrable (fun t => s.momentInterpolant φ (t+h)-s.momentInterpolant φ t) volume ∧
            (∫ t, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|) ≤ h*C φ := by
  obtain ⟨G,B,hG,hB,hExists⟩ := g.finite_fourier_trajectories_spatial_control hg
  obtain ⟨Q,hQ,hVar⟩ := g.finite_moment_variation_uniform hg
  have hTests (φ : periodicEntropySubmodule g.initial.Lx g.initial.Ly) :=
    hVar φ φ.2.1 φ.2.2.1
  choose M hM hVarM using hTests
  let R := g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G
  let C := fun φ : periodicEntropySubmodule g.initial.Lx g.initial.Ly =>
    g.T*(M φ*Q)+g.T*h4Energy g.initial.Lx g.initial.Ly φ*|R|+1
  have hT := g.positive_T
  have hC (φ : periodicEntropySubmodule g.initial.Lx g.initial.Ly) : 0 ≤ C φ := by
    have hE := h4Energy_nonnegative g.initial.Lx g.initial.Ly (φ : ℝ × ℝ → ℝ)
    have hm := hM φ
    dsimp [C]
    positivity
  refine ⟨G,B,C,hG,hB,hC,?_⟩
  intro N hN m κ hκ hκ1
  obtain ⟨s,hu,he,hF,hGrad,hSpace⟩ := hExists N hN m κ hκ
  refine ⟨s,hu,he,hF,hGrad,hSpace,?_⟩
  have hgap : 0 ≤ 1-g.rhoStar := (sub_pos.mpr g.rhoStar_lt_one).le
  have hW : 0 ≤ ∑ i : Fin N, g.tau N*(1-g.rhoStar)*(s.D i.succ).dissipation/8 :=
    Finset.sum_nonneg (fun i _ => div_nonneg
      (mul_nonneg (mul_nonneg (g.tau_positive N hN).le hgap) (s.D i.succ).dissipation_nonnegative) (by norm_num))
  have hpen : (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
      (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R := by
    dsimp [R]
    linarith
  intro φ hspan h hh
  have hv := hVarM φ N hN m κ hκ.le hκ1 s hspan R hpen
  obtain ⟨hi,hb⟩ := s.momentInterpolant_time_translation φ h hh
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left hv hh)⟩
end ClassicalPeriodicScalarCurve
end
end LSV
