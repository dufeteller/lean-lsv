import LSV.LocalizedItoRepresentatives
import Mathlib.Probability.Martingale.OptionalSampling

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Least deterministic grid point at or after a stopping time. -/
def stoppingGridIndex (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (τ : Ω→Icc (0:ℝ) d.T) (n : ℕ) (ω : Ω) : ℕ :=
  Nat.find (show ∃k,τ ω≤d.scalarNormalizationGrid hT.le n k from
    ⟨n+1,by rw [d.scalarNormalizationGrid_end hT]; exact (τ ω).2.2⟩)

def stoppingGridUpper (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (τ : Ω→Icc (0:ℝ) d.T) (n : ℕ) (ω : Ω) : Icc (0:ℝ) d.T :=
  d.scalarNormalizationGrid hT.le n (d.stoppingGridIndex hT τ n ω)

theorem stoppingGridIndex_le_iff (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (τ : Ω→Icc (0:ℝ) d.T) (n : ℕ) (ω : Ω) (k : ℕ) :
    d.stoppingGridIndex hT τ n ω≤k ↔ τ ω≤d.scalarNormalizationGrid hT.le n k := by
  unfold stoppingGridIndex
  constructor
  · intro hk
    exact (show τ ω≤d.scalarNormalizationGrid hT.le n (Nat.find _) from Nat.find_spec (p:=fun k=>τ ω≤d.scalarNormalizationGrid hT.le n k) _).trans (d.scalarNormalizationGrid_monotone hT n hk)
  · intro hk; exact Nat.find_min' _ hk

theorem stoppingGridUpper_ge (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (τ : Ω→Icc (0:ℝ) d.T) (n : ℕ) (ω : Ω) : τ ω≤d.stoppingGridUpper hT τ n ω := by
  unfold stoppingGridUpper stoppingGridIndex
  exact Nat.find_spec (p:=fun k=>τ ω≤d.scalarNormalizationGrid hT.le n k) _

theorem stoppingGridUpper_isStoppingTime (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (τ : Ω→Icc (0:ℝ) d.T) (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T)))) (n : ℕ) :
    IsStoppingTime ℱ (fun ω=>(d.stoppingGridUpper hT τ n ω:WithTop (Icc (0:ℝ) d.T))) := by
  intro t
  have he : {ω | (d.stoppingGridUpper hT τ n ω:WithTop (Icc (0:ℝ) d.T))≤t}=
      ⋃k:ℕ,⋃(_h : d.scalarNormalizationGrid hT.le n k≤t),
        {ω | (τ ω:WithTop (Icc (0:ℝ) d.T))≤d.scalarNormalizationGrid hT.le n k} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,WithTop.coe_le_coe]
    constructor
    · intro h
      exact ⟨d.stoppingGridIndex hT τ n ω,h,d.stoppingGridUpper_ge hT τ n ω⟩
    · rintro ⟨k,hk,hτk⟩
      exact (d.scalarNormalizationGrid_monotone hT n ((d.stoppingGridIndex_le_iff hT τ n ω k).mpr hτk)).trans hk
  rw [he]
  exact MeasurableSet.iUnion (fun k=>MeasurableSet.iUnion (fun hk=>ℱ.mono hk _ (hτ _)))

theorem stoppingGridUpper_countable_range (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (τ : Ω→Icc (0:ℝ) d.T) (n : ℕ) :
    (range (fun ω=>(d.stoppingGridUpper hT τ n ω:WithTop (Icc (0:ℝ) d.T)))).Countable := by
  apply (countable_range (fun k=>(d.scalarNormalizationGrid hT.le n k:WithTop (Icc (0:ℝ) d.T)))).mono
  rintro _ ⟨ω,rfl⟩
  exact ⟨d.stoppingGridIndex hT τ n ω,rfl⟩

theorem stoppingGridUpper_error (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (τ : Ω→Icc (0:ℝ) d.T) (n : ℕ) (ω : Ω) :
    (d.stoppingGridUpper hT τ n ω).1≤(τ ω).1+d.scalarEulerMesh n := by
  by_cases ht : (τ ω).1<d.T
  · obtain ⟨hk,hleft,hright⟩:=d.scalarNormalizationCellIndex_bounds hT n (τ ω).1 ⟨(τ ω).2.1,ht⟩
    have hi := (d.stoppingGridIndex_le_iff hT τ n ω (d.scalarNormalizationCellIndex n (τ ω).1+1)).mpr hright.le
    have hb:=d.scalarNormalizationGrid_monotone hT n hi
    have hc:=d.scalarNormalizationGrid_cell hT n _ hk
    change (d.stoppingGridUpper hT τ n ω).1≤_ at hb
    linarith
  · have he : (τ ω).1=d.T:=le_antisymm (τ ω).2.2 (le_of_not_gt ht)
    exact (d.stoppingGridUpper hT τ n ω).2.2.trans (by rw [he]; linarith [d.scalarEulerMesh_pos hT n])

theorem stoppingGridUpper_tendsto (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (τ : Ω→Icc (0:ℝ) d.T) (ω : Ω) :
    Tendsto (fun n=>d.stoppingGridUpper hT τ n ω) atTop (𝓝 (τ ω)) := by
  apply tendsto_subtype_rng.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds.add (d.scalarEulerMesh_tendsto_zero)))
    (fun n=>d.stoppingGridUpper_ge hT τ n ω) (fun n=>d.stoppingGridUpper_error hT τ n ω)

end OriginalLSVCoefficientValues
end
end LSV
