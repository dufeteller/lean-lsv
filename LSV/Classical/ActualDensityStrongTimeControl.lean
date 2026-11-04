import LSV.ActualDensityStrongTimeControl
import LSV.Classical.UniformConvolutionFiniteRank

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Strong L1 time translations of the actual unsmoothed finite densities.
The two budgets are precisely those already derived from the finite equations. -/
theorem actual_density_strong_time_control (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridDensity (w.1+h) w.2-s.gridDensity w.1 w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ), |s.gridDensity (w.1+h) w.2-s.gridDensity w.1 w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε+h*C := by
  let A := g.T+2*B+1
  have hA : 0 < A := by dsimp [A]; linarith [g.positive_T]
  let r := ε/(8*A)
  have hr : 0 < r := div_pos hε (by positivity)
  have he : 2*r*A=ε/4 := by dsimp [r]; field_simp; ring
  let K := periodicProductKernel g.initial.Lx g.initial.Ly r
  obtain ⟨C,hC,hcontrol⟩ := g.continuous_kernel_time_control hg R K
    (periodicProductKernel_continuous _ _ _) (periodicProductKernel_periodic _ _ _)
    (ε/2) (half_pos hε)
  refine ⟨C,hC,?_⟩
  filter_upwards [hcontrol] with m hm
  intro N hN κ hκ hκ1 s hpen hfish h hh
  have hError := s.grid_smoothing_error r hr
  have hb := s.grid_smoothing_error_uniform g.T B r (g.total_grid_time N hN)
    g.positive_T.le hB hr hfish
  change (∫ w : ℝ × (ℝ × ℝ),
      |periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
      s.gridDensity w.1 w.2| ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ 2*r*A at hb
  rw [he] at hb
  have hEi : Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridDensity w.1 w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
    apply hError.1.neg.congr
    exact ae_of_all _ (fun w => by change -(periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-s.gridDensity w.1 w.2)=_; ring)
  have hEb : (∫ w : ℝ × (ℝ × ℝ), |s.gridDensity w.1 w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε/4 := by
    simpa only [abs_sub_comm] using hb
  obtain ⟨hQi,hQb⟩ := hm N hN κ hκ hκ1 s hpen h hh
  have ht := space_time_translation_transfer (rectangleMeasure g.initial.Lx g.initial.Ly)
    (fun w : ℝ × (ℝ × ℝ) => s.gridDensity w.1 w.2)
    (fun w => periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2)
    h hEi hQi (ε/4) (ε/2+h*C) hEb hQb
  refine ⟨ht.1,ht.2.trans_eq ?_⟩
  ring
/-- Small-time modulus for the densities themselves, with all choices made
before the actual time grid and the selected finite solution. -/
theorem actual_density_strong_time_modulus (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B →
      ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridDensity (w.1+h) w.2-s.gridDensity w.1 w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ), |s.gridDensity (w.1+h) w.2-s.gridDensity w.1 w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε := by
  obtain ⟨C,hC,hcontrol⟩ := g.actual_density_strong_time_control hg R B hB (ε/2) (half_pos hε)
  let δ := ε/(2*(C+1))
  have hden : 0 < 2*(C+1) := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have he : δ*(2*(C+1))=ε := div_mul_cancel₀ ε (ne_of_gt hden)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hcontrol] with m hm
  intro N hN κ hκ hκ1 s hpen hfish h hh hsmall
  obtain ⟨hi,hb⟩ := hm N hN κ hκ hκ1 s hpen hfish h hh
  refine ⟨hi,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hsmall hC]

/-- Both budgets used above belong to a genuinely constructed common family;
neither is an extra assumption on the model. -/
theorem actual_density_two_budget_family (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ ∀ N (hN : 0 < N) m κ,
      0 < κ → ∃ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R ∧
      (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B := by
  obtain ⟨G,B,_,hB,hExists⟩ := g.finite_fourier_trajectories_spatial_control hg
  let R := |g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G|
  refine ⟨B,R,hB,abs_nonneg _,?_⟩
  intro N hN m κ hκ
  obtain ⟨s,_,he,hF,_,_⟩ := hExists N hN m κ hκ
  have hD : 0 ≤ ∑ i : Fin N, g.tau N*(1-g.rhoStar)*(s.D i.succ).dissipation/8 := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (mul_nonneg (g.tau_positive N hN).le
      (sub_pos.mpr g.rhoStar_lt_one).le) (s.D i.succ).dissipation_nonnegative) (by norm_num)
  have hR : g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G ≤ R := le_abs_self _
  exact ⟨s,by linarith,hF⟩
end ClassicalPeriodicScalarCurve
end
end LSV
