import LSV.ScalarEulerUnitPath

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Right grid endpoints keep every test of the past nonanticipative. -/
def scalarEulerRightIndex (d : OriginalLSVCoefficientValues) (n : ℕ) (t : ℝ) : ℕ :=
  ⌈t/d.scalarEulerMesh n⌉₊

theorem scalarEulerRightIndex_bounds (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) :
    d.scalarEulerRightIndex n t≤n+1 ∧
    t.1≤(d.scalarEulerRightIndex n t:ℝ)*d.scalarEulerMesh n ∧
    (d.scalarEulerRightIndex n t:ℝ)*d.scalarEulerMesh n≤t.1+d.scalarEulerMesh n := by
  have hh := d.scalarEulerMesh_pos hT n
  have ht0 : 0≤t.1/d.scalarEulerMesh n := div_nonneg t.2.1 hh.le
  refine ⟨?_,?_,?_⟩
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hh,d.scalarEulerMesh_covers]
    exact t.2.2
  · exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
  · have hl := Nat.cast_le (α:=ℝ).mpr (Nat.ceil_le_floor_add_one (t.1/d.scalarEulerMesh n))
    have hf := Nat.floor_le ht0
    push_cast at hl
    have hu : (d.scalarEulerRightIndex n t:ℝ)≤t.1/d.scalarEulerMesh n+1 := by
      dsimp [scalarEulerRightIndex]; linarith
    have hmul := mul_le_mul_of_nonneg_right hu hh.le
    rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at hmul
    exact hmul

def scalarEulerRightTime (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) : Icc (0:ℝ) d.T :=
  ⟨(d.scalarEulerRightIndex n t:ℝ)*d.scalarEulerMesh n,⟨
    mul_nonneg (Nat.cast_nonneg _) (d.scalarEulerMesh_pos hT n).le,by
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (d.scalarEulerRightIndex_bounds hT n t).1)
        (d.scalarEulerMesh_pos hT n).le).trans_eq (d.scalarEulerMesh_covers n)⟩⟩

theorem scalarEulerRightTime_error (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) :
    0≤(d.scalarEulerRightTime hT n t).1-t.1 ∧
    (d.scalarEulerRightTime hT n t).1-t.1≤d.scalarEulerMesh n := by
  have hb := d.scalarEulerRightIndex_bounds hT n t
  exact ⟨sub_nonneg.mpr hb.2.1,by dsimp [scalarEulerRightTime]; linarith [hb.2.2]⟩

theorem scalarEulerRightTime_tendsto (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (t : Icc (0:ℝ) d.T) :
    Tendsto (fun n=>d.scalarEulerRightTime hT n t) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  have hz : Tendsto (fun n=>(d.scalarEulerRightTime hT n t).1-t.1) atTop (𝓝 0) :=
    squeeze_zero (fun n=>(d.scalarEulerRightTime_error hT n t).1)
      (fun n=>(d.scalarEulerRightTime_error hT n t).2) d.scalarEulerMesh_tendsto_zero
  simpa using hz.add_const t.1

end OriginalLSVCoefficientValues
end
end LSV
