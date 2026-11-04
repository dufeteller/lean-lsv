import LSV.ContinuousKernelTimeControl
import LSV.Classical.FourierFilterTimeControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Strong L1 temporal control after convolution with ANY fixed continuous
periodic spatial kernel. Fourier approximation and its uniform space-time
error are discharged within the proof; no smoothing convergence of p is
assumed. Removing the fixed convolution remains a separate missing step. -/
theorem continuous_kernel_time_control (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : Continuous K) (hpK : PeriodicXY K g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      Integrable (fun w : ℝ × (ℝ × ℝ) =>
        periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity (w.1+h)) w.2-
        periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ),
        |periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity (w.1+h)) w.2-
        periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε+h*C := by
  let δ := ε/(4*g.T*g.initial.Lx*g.initial.Ly)
  have hden : 0 < 4*g.T*g.initial.Lx*g.initial.Ly :=
    mul_pos (mul_pos (mul_pos (by norm_num) g.positive_T) g.initial.hLx) g.initial.hLy
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨a,ha⟩ := periodic_test_real_polynomial_dense g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy K hK hpK δ hδ
  have hP := (realFourierPolynomial_smooth g.initial.Lx g.initial.Ly a).continuous
  obtain ⟨C,hC,hControl⟩ := g.fourier_filter_time_control hg R a (ε/2) (half_pos hε)
  have he : g.T*(g.initial.Lx*g.initial.Ly*δ)=ε/4 := by
    dsimp [δ]
    field_simp [ne_of_gt g.positive_T,ne_of_gt g.initial.hLx,ne_of_gt g.initial.hLy]
  refine ⟨C,hC,?_⟩
  filter_upwards [hControl] with m hm
  intro N hN κ hκ hκ1 s hpen h hh
  have hError := s.grid_convolution_kernel_error K (realFourierPolynomial g.initial.Lx g.initial.Ly a)
    hK hP δ (fun z => by simpa only [abs_sub_comm] using (ha z).le)
  have ht : (N:ℝ)*(g.toScalarGrid N hN).tau=g.T := g.total_grid_time N hN
  rw [ht] at hError
  have hFilter (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
      periodicSpatialConvolution g.initial.Lx g.initial.Ly (realFourierPolynomial g.initial.Lx g.initial.Ly a) p z=
        fourierSpatialFilter g.initial.Lx g.initial.Ly a p z := rfl
  change Integrable (fun w : ℝ × (ℝ × ℝ) =>
      periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly (realFourierPolynomial g.initial.Lx g.initial.Ly a) (s.gridDensity w.1) w.2)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    (∫ w : ℝ × (ℝ × ℝ),
      |periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly (realFourierPolynomial g.initial.Lx g.initial.Ly a) (s.gridDensity w.1) w.2|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ g.T*(g.initial.Lx*g.initial.Ly*δ) at hError
  simp_rw [hFilter] at hError
  obtain ⟨hQi,hQb⟩ := hm N hN κ hκ hκ1 s hpen h hh
  have hTransfer := space_time_translation_transfer (rectangleMeasure g.initial.Lx g.initial.Ly)
    (fun w => periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2)
    (fun w => fourierSpatialFilter g.initial.Lx g.initial.Ly a (s.gridDensity w.1) w.2)
    h hError.1 hQi (g.T*(g.initial.Lx*g.initial.Ly*δ)) (ε/2+h*C) hError.2 hQb
  refine ⟨hTransfer.1,hTransfer.2.trans_eq ?_⟩
  rw [he]
  ring

/-- Genuine small-time L1 modulus for the spatially convolved densities.
All cutoffs precede the time grid and the actual trajectory. -/
theorem continuous_kernel_time_modulus (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : Continuous K) (hpK : PeriodicXY K g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      Integrable (fun w : ℝ × (ℝ × ℝ) =>
        periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity (w.1+h)) w.2-
        periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ),
        |periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity (w.1+h)) w.2-
        periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε := by
  obtain ⟨C,hC,hControl⟩ := g.continuous_kernel_time_control hg R K hK hpK (ε/2) (half_pos hε)
  let δ := ε/(2*(C+1))
  have hc : 0 < 2*(C+1) := by linarith
  have hδ : 0 < δ := div_pos hε hc
  have he : δ*(2*(C+1))=ε := div_mul_cancel₀ ε (ne_of_gt hc)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hControl] with m hm
  intro N hN κ hκ hκ1 s hpen h hh hsmall
  obtain ⟨hi,hb⟩ := hm N hN κ hκ hκ1 s hpen h hh
  refine ⟨hi,?_⟩
  have hmul := mul_le_mul_of_nonneg_right hsmall hC
  nlinarith
end ClassicalPeriodicScalarCurve
end
end LSV
