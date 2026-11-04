import LSV.FinitePeriodicStep
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.LinearAlgebra.Dimension.Free

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Smooth periodic entropy potentials with zero factor mean form a real
subspace. All integrability requirements follow from smoothness on compact
factor periods. -/
def periodicEntropySubmodule (Lx Ly : ℝ) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ PeriodicXY f Lx Ly ∧ ∀ x, marginal Ly f x=0}
  zero_mem' := by
    refine ⟨contDiff_const,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro x
    simp [marginal]
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
    intro x
    change (∫ y in Icc 0 Ly, f (x,y)+g (x,y))=0
    have hfi : Integrable (fun y => f (x,y)) (volume.restrict (Icc 0 Ly)) :=
      (hf.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    have hgi : Integrable (fun y => g (x,y)) (volume.restrict (Icc 0 Ly)) :=
      (hg.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    rw [integral_add hfi hgi]
    change marginal Ly f x+marginal Ly g x=0
    rw [hf.2.2 x,hg.2.2 x,add_zero]
  smul_mem' := by
    intro a f hf
    refine ⟨contDiff_const.mul hf.1,hf.2.1.map (fun t => a*t),?_⟩
    intro x
    change (∫ y in Icc 0 Ly, a*f (x,y))=0
    rw [integral_const_mul]
    change a*marginal Ly f x=0
    rw [hf.2.2 x,mul_zero]

/-- Periodicity extends a zero on the fundamental rectangle to a genuine
global function equality; no global-independence assumption is hidden. -/
theorem periodic_eq_zero_of_rectangle (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (f : ℝ × ℝ → ℝ) (hp : PeriodicXY f Lx Ly)
    (hz : EqOn f (fun _ => 0) (fundamentalRectangle Lx Ly)) : f=0 := by
  funext w
  let x0 := toIcoMod hLx 0 w.1
  let y0 := toIcoMod hLy 0 w.2
  have hx : x0 ∈ Icc 0 Lx := ⟨left_le_toIcoMod hLx 0 w.1,by simpa using (toIcoMod_lt_right hLx 0 w.1).le⟩
  have hy : y0 ∈ Icc 0 Ly := ⟨left_le_toIcoMod hLy 0 w.2,by simpa using (toIcoMod_lt_right hLy 0 w.2).le⟩
  calc
    f w = f (x0,w.2) := ((hp.1 w.2).sub_zsmul_eq (toIcoDiv hLx 0 w.1)).symm
    _ = f (x0,y0) := ((hp.2 x0).sub_zsmul_eq (toIcoDiv hLy 0 w.2)).symm
    _ = 0 := hz ⟨hx,hy⟩

variable {ι : Type*} [Fintype ι]

def finiteEntropySpan (B : ι → ℝ × ℝ → ℝ) : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range B)

instance finiteEntropySpan_finite (B : ι → ℝ × ℝ → ℝ) :
    FiniteDimensional ℝ (finiteEntropySpan B) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range B)

def finiteEntropySpanBasis (B : ι → ℝ × ℝ → ℝ) :
    Module.Basis (Fin (Module.finrank ℝ (finiteEntropySpan B))) ℝ (finiteEntropySpan B) :=
  Module.finBasis ℝ (finiteEntropySpan B)

def finiteEntropySpanBasisFunctions (B : ι → ℝ × ℝ → ℝ)
    (i : Fin (Module.finrank ℝ (finiteEntropySpan B))) : ℝ × ℝ → ℝ :=
  (finiteEntropySpanBasis B i).1

theorem finiteEntropySpan_le_profile (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, B i ∈ periodicEntropySubmodule Lx Ly) :
    finiteEntropySpan B ≤ periodicEntropySubmodule Lx Ly := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hB i

theorem finiteEntropySpanBasis_profile (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, B i ∈ periodicEntropySubmodule Lx Ly)
    (i : Fin (Module.finrank ℝ (finiteEntropySpan B))) :
    finiteEntropySpanBasisFunctions B i ∈ periodicEntropySubmodule Lx Ly :=
  finiteEntropySpan_le_profile Lx Ly B hB (finiteEntropySpanBasis B i).2

/-- Taking a basis of the span DISCHARGES the independence premise. The
original finite generating family may be redundant. This applies in
particular to Fourier generators after their elementary profiles are proved. -/
theorem finiteEntropySpanBasis_independent (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, B i ∈ periodicEntropySubmodule Lx Ly) :
    FiniteBasisIndependentOnRectangle Lx Ly (finiteEntropySpanBasisFunctions B) := by
  intro c hc
  have hper := finiteEntropyPotential_periodic Lx Ly (finiteEntropySpanBasisFunctions B)
    (fun i => (finiteEntropySpanBasis_profile Lx Ly B hB i).2.1) c
  have hz := periodic_eq_zero_of_rectangle Lx Ly hLx hLy _ hper hc
  have hs : (∑ i, c i • finiteEntropySpanBasis B i)=0 := by
    apply Subtype.ext
    funext w
    have hzw := congrFun hz w
    simpa [finiteEntropySpanBasisFunctions,finiteEntropyPotential] using hzw
  funext i
  have hr := congrArg (fun v : finiteEntropySpan B => (finiteEntropySpanBasis B).repr v i) hs
  simpa [Finsupp.single_apply] using hr

/-- Every test in the finite span has actual coordinates in the constructed
basis. This discharges representation when extending the solved coordinate
equations to all tests in the finite Fourier space. -/
theorem finiteEntropySpanBasis_representation (B : ι → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (hf : f ∈ finiteEntropySpan B) :
    ∃ b : Fin (Module.finrank ℝ (finiteEntropySpan B)) → ℝ,
      finiteEntropyPotential (finiteEntropySpanBasisFunctions B) b=f := by
  let v : finiteEntropySpan B := ⟨f,hf⟩
  refine ⟨fun i => (finiteEntropySpanBasis B).repr v i,?_⟩
  funext w
  let ev : finiteEntropySpan B →ₗ[ℝ] ℝ := (LinearMap.proj w).comp (finiteEntropySpan B).subtype
  have he := congrArg ev ((finiteEntropySpanBasis B).sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he

namespace PeriodicLSVCoefficients

/-- A solved periodic implicit step for ANY finite smooth periodic mean-zero
family, with independence obtained by a constructed basis of its span. -/
theorem finite_periodic_step_from_generators (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ κ ρstar : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, B i ∈ periodicEntropySubmodule d.Lx d.Ly) :
    ∃ c : Fin (Module.finrank ℝ (finiteEntropySpan B)) → ℝ,
      d.penalizedFiniteResidual q dOld.p τ κ (finiteEntropySpanBasisFunctions B) c=0 := by
  exact d.finite_periodic_step_exists dOld hLx hLy q τ κ ρstar hτ hκ hq hpq hpqper hscalar hρ hρstar
    (finiteEntropySpanBasisFunctions B) (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B hB i).1)
    (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B hB i).2.1)
    (finiteEntropySpanBasis_independent d.Lx d.Ly d.hLx d.hLy B hB)
end PeriodicLSVCoefficients
end
end LSV
