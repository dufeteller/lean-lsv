import LSV.ScalarPathAverageConvergence
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A concrete deterministic grid, clamped after the terminal time. -/
def scalarNormalizationGrid (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n k : ℕ) : Icc (0:ℝ) d.T := scalarTimeClamp d.T hT ((k:ℝ)*d.scalarEulerMesh n)

theorem scalarNormalizationGrid_monotone (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) : Monotone (d.scalarNormalizationGrid hT.le n) := by
  intro j k hjk
  change max 0 (min d.T ((j:ℝ)*d.scalarEulerMesh n))≤max 0 (min d.T ((k:ℝ)*d.scalarEulerMesh n))
  exact max_le_max le_rfl (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) (d.scalarEulerMesh_pos hT n).le))

theorem scalarNormalizationGrid_value (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n k : ℕ) (hk : k≤n+1) :
    (d.scalarNormalizationGrid hT.le n k).1=(k:ℝ)*d.scalarEulerMesh n := by
  apply scalarTimeClamp_value
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (d.scalarEulerMesh_pos hT n).le,?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (d.scalarEulerMesh_pos hT n).le).trans_eq
    (d.scalarEulerMesh_covers n)

theorem scalarNormalizationGrid_cell (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n k : ℕ) (hk : k<n+1) :
    (d.scalarNormalizationGrid hT.le n (k+1)).1-(d.scalarNormalizationGrid hT.le n k).1=
      d.scalarEulerMesh n := by
  rw [d.scalarNormalizationGrid_value hT n (k+1) (Nat.succ_le_of_lt hk),
    d.scalarNormalizationGrid_value hT n k hk.le]
  push_cast
  ring

def scalarNormalizationCellIndex (d : OriginalLSVCoefficientValues) (n : ℕ) (t : ℝ) : ℕ :=
  ⌊t/d.scalarEulerMesh n⌋₊

theorem scalarNormalizationCellIndex_bounds (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (t : ℝ) (ht : t∈Ico 0 d.T) :
    d.scalarNormalizationCellIndex n t<n+1 ∧
    (d.scalarNormalizationGrid hT.le n (d.scalarNormalizationCellIndex n t)).1≤t ∧
    t<(d.scalarNormalizationGrid hT.le n (d.scalarNormalizationCellIndex n t+1)).1 := by
  have hh := d.scalarEulerMesh_pos hT n
  have ht0 := div_nonneg ht.1 hh.le
  have hk : d.scalarNormalizationCellIndex n t<n+1 := by
    apply (Nat.floor_lt ht0).mpr
    rw [div_lt_iff₀ hh,d.scalarEulerMesh_covers]
    exact ht.2
  refine ⟨hk,?_,?_⟩
  · rw [d.scalarNormalizationGrid_value hT n _ hk.le]
    exact (le_div_iff₀ hh).mp (Nat.floor_le ht0)
  · rw [d.scalarNormalizationGrid_value hT n _ (Nat.succ_le_of_lt hk)]
    have h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t/d.scalarEulerMesh n))
    simpa only [scalarNormalizationCellIndex,Nat.cast_succ] using h

/-- The effective normalization integrand on the concrete time grid. -/
def scalarNormalizationStepField (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  d.scalarNormalizationStep (d.scalarNormalizationGrid hT n) (d.scalarNormalizationCellIndex n t) z

theorem scalarNormalizationStepField_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) : Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarNormalizationStepField hT n p.1 p.2) := by
  have hH (k : ℕ) : Measurable (d.scalarNormalizationStep (d.scalarNormalizationGrid hT n) k) := by
    unfold scalarNormalizationStep
    split_ifs
    · exact (((d.scalarEulerVariance_measurable _ _).comp
        (ContinuousMap.measurable_eval _)).sqrt).inv
    · exact measurable_const
  have hg : Measurable (fun p : ℕ × C(Icc (0:ℝ) d.T,ℝ) =>
      d.scalarNormalizationStep (d.scalarNormalizationGrid hT n) p.1 p.2) :=
    measurable_from_prod_countable_right hH
  have hk : Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarNormalizationCellIndex n p.1) :=
    (measurable_fst.div_const (d.scalarEulerMesh n)).nat_floor
  simpa only [scalarNormalizationStepField,Function.comp_def] using hg.comp (hk.prodMk measurable_snd)

theorem scalarNormalizationStepField_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarNormalizationStepField hT n t z|≤(Real.sqrt d.amin)⁻¹ :=
  d.scalarNormalizationStep_bound _ _ z

/-- Actual time-averaged, left-adapted integrands converge at almost every
time along each continuous path. This is not a time-continuity assumption. -/
theorem scalarNormalizationStepField_ae_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      Tendsto (fun n => d.scalarNormalizationStepField hT.le n t z) atTop
        (𝓝 (d.scalarNormalizationReal hT.le t z)) := by
  filter_upwards [ae_restrict_of_ae (d.scalarPath_frozen_average_ae_tendsto hT.le L hL z),
    ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne d.T)] with t ht htime hne
  have ht' : t∈Ico 0 d.T := ⟨htime.1.le,htime.2.lt_of_ne hne⟩
  let s := fun n => d.scalarNormalizationGrid hT.le n (d.scalarNormalizationCellIndex n t)
  let u := fun n => d.scalarNormalizationGrid hT.le n (d.scalarNormalizationCellIndex n t+1)
  have hcell (n : ℕ) : (u n).1-(s n).1=d.scalarEulerMesh n :=
    d.scalarNormalizationGrid_cell hT n _ (d.scalarNormalizationCellIndex_bounds hT n t ht').1
  have hpos (n : ℕ) : s n<u n := by
    change (s n).1<(u n).1
    have h := d.scalarEulerMesh_pos hT n
    rw [← hcell n] at h
    exact sub_pos.mp h
  have havg := ht s u hpos (fun n => (d.scalarNormalizationCellIndex_bounds hT n t ht').2.1)
    (fun n => (d.scalarNormalizationCellIndex_bounds hT n t ht').2.2.le)
    (by simpa only [hcell] using d.scalarEulerMesh_tendsto_zero)
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (t,z (scalarTimeClamp d.T hT.le t))
  have hn := havg.sqrt.inv₀ (Real.sqrt_pos.mpr (d.amin_pos.trans_le ha.1)).ne'
  have he (n : ℕ) : d.scalarNormalizationStepField hT.le n t z=
      (Real.sqrt (d.scalarEulerVariance (s n).1 ((u n).1-(s n).1) (z (s n))))⁻¹ := by
    unfold scalarNormalizationStepField scalarNormalizationStep
    rw [ite_eq_left (by change 0<(u n).1-(s n).1; rw [hcell]; exact d.scalarEulerMesh_pos hT n)]
  simpa only [he,scalarNormalizationReal] using hn

end OriginalLSVCoefficientValues
end
end LSV
