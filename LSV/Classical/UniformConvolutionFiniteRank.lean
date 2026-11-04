import LSV.UniformConvolutionFiniteRank
import LSV.Classical.ContinuousKernelTimeControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Every fixed continuous periodic convolution of the constructed density
family is uniformly approximated in full space-time L1 by an explicitly
finite-rank operator of the SAME density moments. No approximation of the
identity, no density limit, and no compactness conclusion is assumed here. -/
theorem uniform_convolution_finite_rank (g : ClassicalPeriodicScalarCurve)
    (K : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ N (hN : 0 < N) m κ
      (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ),
      Integrable (fun w : ℝ × (ℝ × ℝ) =>
        periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
        finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
          (fourierFilterTests g.initial.Lx g.initial.Ly)
          (fourierFilterOutputs g.initial.Lx g.initial.Ly a) (s.gridDensity w.1) w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ),
        |periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
        finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
          (fourierFilterTests g.initial.Lx g.initial.Ly)
          (fourierFilterOutputs g.initial.Lx g.initial.Ly a) (s.gridDensity w.1) w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε := by
  let δ := ε/(g.T*g.initial.Lx*g.initial.Ly)
  have hd : 0 < g.T*g.initial.Lx*g.initial.Ly := mul_pos (mul_pos g.positive_T g.initial.hLx) g.initial.hLy
  have hδ : 0 < δ := div_pos hε hd
  obtain ⟨a,ha⟩ := periodic_test_real_polynomial_dense g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy K hK hpK δ hδ
  have hP := (realFourierPolynomial_smooth g.initial.Lx g.initial.Ly a).continuous
  have he : g.T*(g.initial.Lx*g.initial.Ly*δ)=ε := by
    dsimp [δ]
    field_simp [ne_of_gt g.positive_T,ne_of_gt g.initial.hLx,ne_of_gt g.initial.hLy]
  refine ⟨a,?_⟩
  intro N hN m κ s
  have hError := s.grid_convolution_kernel_error K (realFourierPolynomial g.initial.Lx g.initial.Ly a)
    hK hP δ (fun z => by simpa only [abs_sub_comm] using (ha z).le)
  have ht : (N:ℝ)*(g.toScalarGrid N hN).tau=g.T := g.total_grid_time N hN
  rw [ht] at hError
  have hQ (t : ℝ) (z : ℝ × ℝ) :
      periodicSpatialConvolution g.initial.Lx g.initial.Ly (realFourierPolynomial g.initial.Lx g.initial.Ly a)
        (s.gridDensity t) z=
      finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
        (fourierFilterTests g.initial.Lx g.initial.Ly)
        (fourierFilterOutputs g.initial.Lx g.initial.Ly a) (s.gridDensity t) z :=
    fourierSpatialFilter_finiteRank g.initial.Lx g.initial.Ly a (s.gridDensity t)
      (s.gridDensity_smooth_slice t).continuous z
  change Integrable (fun w : ℝ × (ℝ × ℝ) =>
      periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly (realFourierPolynomial g.initial.Lx g.initial.Ly a)
        (s.gridDensity w.1) w.2) (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    (∫ w : ℝ × (ℝ × ℝ),
      |periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-
      periodicSpatialConvolution g.initial.Lx g.initial.Ly (realFourierPolynomial g.initial.Lx g.initial.Ly a)
        (s.gridDensity w.1) w.2| ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ g.T*(g.initial.Lx*g.initial.Ly*δ) at hError
  rw [he] at hError
  simp_rw [hQ] at hError
  exact hError
end ClassicalPeriodicScalarCurve
end
end LSV
