import LSV.PeriodicSpatialTranslations

open MeasureTheory Set
open scoped ContDiff BigOperators
namespace LSV
noncomputable section

/-- Discrete time Cauchy--Schwarz keeps the actual cell lengths. -/
theorem finite_weighted_time_cauchy {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (F : Fin N → ℝ) :
    (∑ i, τ*F i)^2 ≤ ((N:ℝ)*τ)*(∑ i, τ*(F i)^2) := by
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun _ : Fin N => τ) (g := fun i => τ*(F i)^2) (r := fun i => τ*F i)
    (fun _ _ => hτ) (fun i _ => mul_nonneg hτ (sq_nonneg _))
    (fun i _ => by nlinarith [sq_nonneg (τ*F i)])
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- Uniform spatial translation control of the same finite trajectory,
from its actual density Fisher bound. No compactness criterion is assumed. -/
theorem spatial_translation_sum_squared (s : g.FiniteFourierTrajectory m κ)
    (hτ : 0 ≤ g.tau) (T : ℝ) (hTime : (N:ℝ)*g.tau=T) (B : ℝ)
    (hF : (∑ i : Fin N, g.tau*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B)
    (h : ℝ × ℝ) :
    (∑ i : Fin N, g.tau*(s.D i.succ).spatialTranslationL1 h)^2 ≤
      2*T*B*(|h.1|+|h.2|)^2 := by
  let H := |h.1|+|h.2|
  have hH : 0 ≤ H := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hT : 0 ≤ T := by rw [← hTime]; positivity
  have hgrad := s.gradient_sum_bound hτ B hF
  have hcs := finite_weighted_time_cauchy g.tau hτ (fun i : Fin N => (s.D i.succ).gradientL1)
  rw [hTime] at hcs
  have hsum : (∑ i : Fin N, g.tau*(s.D i.succ).spatialTranslationL1 h) ≤
      H*(∑ i : Fin N, g.tau*(s.D i.succ).gradientL1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left ((s.D i.succ).spatial_translation_L1_bound h) hτ using 1 <;> ring
  have hΔ : 0 ≤ ∑ i : Fin N, g.tau*(s.D i.succ).spatialTranslationL1 h := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg hτ
    exact integral_nonneg (fun x => integral_nonneg (fun y => abs_nonneg _))
  have hG : 0 ≤ H*(∑ i : Fin N, g.tau*(s.D i.succ).gradientL1) := by
    apply mul_nonneg hH
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg hτ
    exact add_nonneg (integral_nonneg (fun x => integral_nonneg (fun y => abs_nonneg _)))
      (integral_nonneg (fun x => integral_nonneg (fun y => abs_nonneg _)))
  calc
    _ ≤ (H*(∑ i : Fin N, g.tau*(s.D i.succ).gradientL1))^2 := by
      have hh := mul_le_mul hsum hsum hΔ hG
      nlinarith
    _ = H^2*(∑ i : Fin N, g.tau*(s.D i.succ).gradientL1)^2 := by ring
    _ ≤ H^2*(T*(∑ i : Fin N, g.tau*(s.D i.succ).gradientL1^2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ H^2*(T*(2*B)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad hT) (sq_nonneg _)
    _ = _ := by dsimp [H]; ring
end PeriodicScalarGrid.FiniteFourierTrajectory

namespace SmoothPeriodicScalarCurve

/-- The constructed family carries all finite equations, entropy and H4
bounds, Fisher bounds, actual W1,1-gradient bounds, and spatial translations
TOGETHER. This is the spatial part of the forthcoming compactness argument;
time translations and subsequence extraction remain to prove. -/
theorem finite_fourier_trajectories_spatial_control (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ G B : ℝ, 0 ≤ G ∧ 0 ≤ B ∧ ∀ N (hN : 0 < N) m κ, 0 < κ →
      ∃ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
        (∀ k, (s.D k).conditionalEntropy ≤ g.initial.conditionalEntropy+g.T*G) ∧
        (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
          (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i)))+
        (∑ i : Fin N, g.tau N*(1-g.rhoStar)*(s.D i.succ).dissipation/8) ≤
          g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G ∧
        (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B ∧
        (∑ i : Fin N, g.tau N*(s.D i.succ).gradientL1^2) ≤ 2*B ∧
        ∀ h : ℝ × ℝ,
          (∑ i : Fin N, g.tau N*(s.D i.succ).spatialTranslationL1 h)^2 ≤
            2*g.T*B*(|h.1|+|h.2|)^2 := by
  obtain ⟨G,B,hG,hB,hexists⟩ := g.finite_fourier_trajectories_with_fisher hg
  refine ⟨G,B,hG,hB,?_⟩
  intro N hN m κ hκ
  obtain ⟨s,hu,he,hf⟩ := hexists N hN m κ hκ
  refine ⟨s,hu,he,hf,s.gradient_sum_bound (g.tau_positive N hN).le B hf,?_⟩
  exact fun h => s.spatial_translation_sum_squared (g.tau_positive N hN).le g.T
    (g.total_grid_time N hN) B hf h
end SmoothPeriodicScalarCurve
end
end LSV
