import LSV.ActualDensityFiniteRankApproximation
import LSV.Classical.ActualDensityStrongTimeControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Uniform spatial finite-rank approximation of the actual UNSMOOTHED
finite densities. The Fourier kernel and smoothing radius are constructed
before any grid or trajectory, from the already established Fisher budget. -/
theorem actual_density_uniform_finite_rank (g : ClassicalPeriodicScalarCurve)
    (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ N (hN : 0 < N) m κ
      (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ),
      (∑ i : Fin N, g.tau N*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B →
      Integrable (fun w : ℝ × (ℝ × ℝ) => s.gridDensity w.1 w.2-
        finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
          (fourierFilterTests g.initial.Lx g.initial.Ly)
          (fourierFilterOutputs g.initial.Lx g.initial.Ly a) (s.gridDensity w.1) w.2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w : ℝ × (ℝ × ℝ), |s.gridDensity w.1 w.2-
        finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
          (fourierFilterTests g.initial.Lx g.initial.Ly)
          (fourierFilterOutputs g.initial.Lx g.initial.Ly a) (s.gridDensity w.1) w.2|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) ≤ ε := by
  let A := g.T+2*B+1
  have hA : 0 < A := by dsimp [A]; linarith [g.positive_T]
  let r := ε/(4*A)
  have hr : 0 < r := div_pos hε (by positivity)
  have he : 2*r*A=ε/2 := by dsimp [r]; field_simp; ring
  let K := periodicProductKernel g.initial.Lx g.initial.Ly r
  obtain ⟨a,ha⟩ := g.uniform_convolution_finite_rank K (periodicProductKernel_continuous _ _ _)
    (periodicProductKernel_periodic _ _ _) (ε/2) (half_pos hε)
  refine ⟨a,?_⟩
  intro N hN m κ s hfish
  let P := fun w : ℝ × (ℝ × ℝ) => s.gridDensity w.1 w.2
  let Q := fun w : ℝ × (ℝ × ℝ) => periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2
  let H := fun w : ℝ × (ℝ × ℝ) => finiteRankDensity g.initial.Lx g.initial.Ly
    (a.support.product (Finset.univ : Finset Bool)) (fourierFilterTests g.initial.Lx g.initial.Ly)
    (fourierFilterOutputs g.initial.Lx g.initial.Ly a) (s.gridDensity w.1) w.2
  let μ : Measure (ℝ × (ℝ × ℝ)) := volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)
  have hError := s.grid_smoothing_error r hr
  have hi : Integrable (fun w => P w-Q w) μ := by
    apply hError.1.neg.congr
    exact ae_of_all _ (fun w => by
      change -(periodicSpatialConvolution g.initial.Lx g.initial.Ly K (s.gridDensity w.1) w.2-s.gridDensity w.1 w.2)=_
      dsimp [P,Q]; ring)
  have hb := s.grid_smoothing_error_uniform g.T B r (g.total_grid_time N hN)
    g.positive_T.le hB hr hfish
  change (∫ w, |Q w-P w| ∂μ) ≤ 2*r*A at hb
  rw [he] at hb
  have hb' : (∫ w, |P w-Q w| ∂μ) ≤ ε/2 := by simpa only [abs_sub_comm] using hb
  obtain ⟨hQi,hQb⟩ := ha N hN m κ s
  change Integrable (fun w => Q w-H w) μ at hQi
  change (∫ w, |Q w-H w| ∂μ) ≤ ε/2 at hQb
  have hsum : Integrable (fun w => (P w-Q w)+(Q w-H w)) μ := hi.add hQi
  have hfinal : Integrable (fun w => P w-H w) μ := by
    apply hsum.congr
    exact ae_of_all _ (fun w => by ring)
  refine ⟨hfinal,?_⟩
  have hAbs : Integrable (fun w => |P w-Q w|+|Q w-H w|) μ := hi.abs.add hQi.abs
  have hm := integral_mono hfinal.abs hAbs (fun w => abs_sub_le (P w) (Q w) (H w))
  rw [integral_add hi.abs hQi.abs] at hm
  linarith
end ClassicalPeriodicScalarCurve
end
end LSV
