import LSV.ScalarWeakExistenceUniqueness
import LSV.ElementaryIntegralComposition

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Euler recursion driven by a specified noise path, rather than a law
selected by compactness. Time averages retain Borel time dependence. -/
def scalarDrivenEulerState (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => ξ
  | k+1 => fun ω =>
      let x := d.scalarDrivenEulerState hT n ξ W k ω
      let a := d.scalarEulerVariance (d.scalarNormalizationGrid hT n k).1 (d.scalarEulerMesh n) x
      x-d.scalarEulerMesh n*a/2+Real.sqrt a*
        (W (d.scalarNormalizationGrid hT n (k+1)) ω-W (d.scalarNormalizationGrid hT n k) ω)

def scalarDrivenEulerVariance (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  d.scalarEulerVariance (d.scalarNormalizationGrid hT n k).1 (d.scalarEulerMesh n)
    (d.scalarDrivenEulerState hT n ξ W k ω)

def scalarDrivenEulerDiffusion (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ := Real.sqrt (d.scalarDrivenEulerVariance hT n ξ W k ω)

/-- Continuous interpolation uses the actual Brownian increments inside
each cell. It is not polygonal interpolation of the noise. -/
def scalarDrivenEulerProcess (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (t : Icc (0:ℝ) d.T) (ω : Ω) : ℝ :=
  ξ ω-elementaryMartingaleProcess (fun t (_ : Ω) => t.1)
    (d.scalarNormalizationGrid hT n) (d.scalarDrivenEulerVariance hT n ξ W) (n+1) t ω/2+
    elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
      (d.scalarDrivenEulerDiffusion hT n ξ W) (n+1) t ω

theorem scalarDrivenEulerVariance_bounds (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ) (k : ℕ) (ω : Ω) :
    d.amin≤d.scalarDrivenEulerVariance hT.le n ξ W k ω ∧
      d.scalarDrivenEulerVariance hT.le n ξ W k ω≤d.amax :=
  d.scalarEulerVariance_bounds _ _ (d.scalarEulerMesh_pos hT n) _

theorem scalarDrivenEulerDiffusion_bound (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ) (k : ℕ) (ω : Ω) :
    |d.scalarDrivenEulerDiffusion hT.le n ξ W k ω|≤Real.sqrt d.amax := by
  rw [scalarDrivenEulerDiffusion,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (d.scalarDrivenEulerVariance_bounds hT n ξ W k ω).2

theorem scalarDrivenEulerState_stronglyAdapted (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ ⟨0,⟨le_rfl,hT.le⟩⟩] ξ)
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : StronglyAdapted ℱ W) :
    ∀ k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)]
      (d.scalarDrivenEulerState hT.le n ξ W k) := by
  intro k
  induction k with
  | zero =>
    exact hξ.mono (ℱ.mono (d.scalarNormalizationGrid hT.le n 0).2.1)
  | succ k ih =>
    have ha : StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)]
        (d.scalarDrivenEulerVariance hT.le n ξ W k) :=
      ((d.scalarEulerVariance_measurable _ _).comp ih.measurable).stronglyMeasurable
    have hmono := ℱ.mono (d.scalarNormalizationGrid_monotone hT n (Nat.le_succ k))
    change StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n (k+1))]
      (fun ω => d.scalarDrivenEulerState hT.le n ξ W k ω-
        d.scalarEulerMesh n*d.scalarDrivenEulerVariance hT.le n ξ W k ω/2+
        Real.sqrt (d.scalarDrivenEulerVariance hT.le n ξ W k ω)*
          (W (d.scalarNormalizationGrid hT.le n (k+1)) ω-W (d.scalarNormalizationGrid hT.le n k) ω))
    exact (((ih.mono hmono).measurable.sub (((ha.mono hmono).measurable.const_mul _).div_const 2)).add
      ((ha.mono hmono).measurable.sqrt.mul ((hW _).measurable.sub ((hW _).mono hmono).measurable))).stronglyMeasurable

theorem scalarDrivenEulerVariance_stronglyMeasurable (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ ⟨0,⟨le_rfl,hT.le⟩⟩] ξ)
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : StronglyAdapted ℱ W) (k : ℕ) :
    StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)]
      (d.scalarDrivenEulerVariance hT.le n ξ W k) :=
  ((d.scalarEulerVariance_measurable _ _).comp
    (d.scalarDrivenEulerState_stronglyAdapted hT n ℱ ξ hξ W hW k).measurable).stronglyMeasurable

theorem scalarDrivenEulerProcess_grid (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (k : ℕ) (hk : k≤n+1) (ω : Ω) :
    d.scalarDrivenEulerProcess hT.le n ξ W (d.scalarNormalizationGrid hT.le n k) ω=
      d.scalarDrivenEulerState hT.le n ξ W k ω := by
  induction k with
  | zero =>
    have he (j : ℕ) : d.scalarNormalizationGrid hT.le n 0≤d.scalarNormalizationGrid hT.le n j :=
      d.scalarNormalizationGrid_monotone hT n (Nat.zero_le j)
    simp only [scalarDrivenEulerProcess,scalarDrivenEulerState,elementaryMartingaleProcess,
      elementaryMartingaleSegment,min_eq_left (he _),sub_self,mul_zero,Finset.sum_const_zero,
      zero_div,sub_zero,add_zero]
  | succ k ih =>
    have hh := ih (by omega)
    have hd := elementaryMartingaleProcess_grid_increment (fun t (_ : Ω) => (t:Icc (0:ℝ) d.T).1)
      (d.scalarNormalizationGrid hT.le n) (d.scalarNormalizationGrid_monotone hT n)
      (d.scalarDrivenEulerVariance hT.le n ξ W) (n+1) k (by omega) ω
    have hm := elementaryMartingaleProcess_grid_increment W
      (d.scalarNormalizationGrid hT.le n) (d.scalarNormalizationGrid_monotone hT n)
      (d.scalarDrivenEulerDiffusion hT.le n ξ W) (n+1) k (by omega) ω
    rw [d.scalarNormalizationGrid_cell hT n k (by omega)] at hd
    simp only [scalarDrivenEulerProcess] at hh ⊢
    change _=d.scalarDrivenEulerState hT.le n ξ W k ω-
      d.scalarEulerMesh n*d.scalarDrivenEulerVariance hT.le n ξ W k ω/2+
      d.scalarDrivenEulerDiffusion hT.le n ξ W k ω*
        (W (d.scalarNormalizationGrid hT.le n (k+1)) ω-W (d.scalarNormalizationGrid hT.le n k) ω)
    linarith

theorem scalarDrivenEulerProcess_continuous (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (hW : ∀ ω,Continuous (fun t => W t ω)) (ω : Ω) :
    Continuous (fun t => d.scalarDrivenEulerProcess hT n ξ W t ω) := by
  exact (continuous_const.sub
    ((elementaryMartingaleProcess_continuous _ (fun _ => continuous_subtype_val) _ _ _ ω).div_const 2)).add
    (elementaryMartingaleProcess_continuous W hW _ _ _ ω)

end OriginalLSVCoefficientValues
end
end LSV
