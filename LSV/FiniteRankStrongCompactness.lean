import LSV.L1SpatialTensor

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Compactness of a finite sum of separated functions is derived from
strong temporal compactness of the same scalar coefficients. -/
theorem finite_tensor_range_totallyBounded {ι : Type*} (I : Finset ι)
    (ν : Measure (ℝ × ℝ)) [SFinite ν] (b : ι → ℝ × ℝ → ℝ) (hb : ∀ i, Integrable (b i) ν)
    (u : ι → ℕ → Lp ℝ 1 (volume : Measure ℝ))
    (hu : ∀ i, TotallyBounded (Set.range (u i))) :
    TotallyBounded (Set.range (fun n => ∑ i ∈ I, L1SpatialTensor ν (b i) (hb i) (u i n))) := by
  classical
  let K := Set.pi Set.univ (fun i => closure (Set.range (u i)))
  have hK : IsCompact K := isCompact_univ_pi (fun i =>
    (hu i).closure.isCompact_of_isClosed isClosed_closure)
  let F := fun c : ι → Lp ℝ 1 (volume : Measure ℝ) => ∑ i ∈ I, L1SpatialTensor ν (b i) (hb i) (c i)
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i _
    exact (L1SpatialTensor_uniformContinuous ν (b i) (hb i)).continuous.comp (continuous_apply i)
  apply (hK.image hF).totallyBounded.subset
  rintro x ⟨n,rfl⟩
  refine ⟨fun i => u i n,?_,rfl⟩
  exact fun i _ => subset_closure (Set.mem_range_self n)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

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
end SelectedFiniteDensitySequence
end
end LSV
