import LSV.FiniteRankStrongCompactness
import LSV.Classical.L1TimeZeroExtension

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def fourierReconstructionL1 (a : (Fin 2 → ℤ) →₀ ℂ) (n : ℕ) :
    Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
  ∑ i ∈ a.support.product (Finset.univ : Finset Bool),
    L1SpatialTensor (rectangleMeasure g.initial.Lx g.initial.Ly)
      (fourierFilterOutputs g.initial.Lx g.initial.Ly a i)
      (continuous_rect_integrable g.initial.Lx g.initial.Ly
        (fun x y => fourierFilterOutputs g.initial.Lx g.initial.Ly a i (x,y))
        (fourierFilterOutputs_continuous g.initial.Lx g.initial.Ly a i))
      (S.extendedFourierMomentL1 n (i.1 0) (i.1 1) i.2)

theorem fourier_reconstruction_totallyBounded (hg : g.SmoothFactorTimeProfile)
    (a : (Fin 2 → ℤ) →₀ ℂ) : TotallyBounded (Set.range (S.fourierReconstructionL1 a)) := by
  exact finite_tensor_range_totallyBounded _ _ _ _ _
    (fun i => S.extended_fourier_moment_totallyBounded hg (i.1 0) (i.1 1) i.2)

/-- The compact reconstruction uses the original density moments, not
independent coefficients introduced to obtain compactness. -/
theorem fourier_reconstruction_representative (a : (Fin 2 → ℤ) →₀ ℂ) (n : ℕ) :
    S.fourierReconstructionL1 a n =ᵐ[(volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)]
      (fun w => finiteRankDensity g.initial.Lx g.initial.Ly
        (a.support.product (Finset.univ : Finset Bool))
        (fourierFilterTests g.initial.Lx g.initial.Ly)
        (fourierFilterOutputs g.initial.Lx g.initial.Ly a) ((S.trajectory n).gridDensity w.1) w.2) := by
  let I := a.support.product (Finset.univ : Finset Bool)
  let b := fourierFilterOutputs g.initial.Lx g.initial.Ly a
  have hb (i) : Integrable (b i) (rectangleMeasure g.initial.Lx g.initial.Ly) := continuous_rect_integrable g.initial.Lx g.initial.Ly
    (fun x y => b i (x,y)) (fourierFilterOutputs_continuous g.initial.Lx g.initial.Ly a i)
  let U := fun i => L1SpatialTensor (rectangleMeasure g.initial.Lx g.initial.Ly) (b i) (hb i)
    (S.extendedFourierMomentL1 n (i.1 0) (i.1 1) i.2)
  have hrep i := L1SpatialTensor_representative (rectangleMeasure g.initial.Lx g.initial.Ly) (b i) (hb i) _ _
    (S.extended_fourier_moment_representative n (i.1 0) (i.1 1) i.2)
  have hall := (ae_all_iff).mpr hrep
  have hsum := Lp.coeFn_finsetSum I U
  filter_upwards [hall,hsum] with w hw hs
  change (∑ i ∈ I, U i) w= _
  rw [hs]
  simp only [Finset.sum_apply,finiteRankDensity]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [U]
  rw [hw i]
  dsimp [b,fourierFilterTests]
  ring
end ClassicalSelectedFiniteDensitySequence
end
end LSV
