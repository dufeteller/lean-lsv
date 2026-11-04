import LSV.PlanarContinuousPathLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Right grid endpoints keep every test of the past nonanticipative. -/
def planarEulerRightIndex (T : ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  ⌈t/planarEulerMesh T n⌉₊

theorem planarEulerRightIndex_bounds (T : ℝ) (hT : 0<T)
    (n : ℕ) (t : Icc (0:ℝ) T) :
    planarEulerRightIndex T n t≤n+1 ∧
    t.1≤(planarEulerRightIndex T n t:ℝ)*planarEulerMesh T n ∧
    (planarEulerRightIndex T n t:ℝ)*planarEulerMesh T n≤t.1+planarEulerMesh T n := by
  have hh := planarEulerMesh_pos T hT n
  have ht0 : 0≤t.1/planarEulerMesh T n := div_nonneg t.2.1 hh.le
  refine ⟨?_,?_,?_⟩
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hh,planarEulerMesh_covers T]
    exact t.2.2
  · exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
  · have hl := Nat.cast_le (α:=ℝ).mpr (Nat.ceil_le_floor_add_one (t.1/planarEulerMesh T n))
    have hf := Nat.floor_le ht0
    push_cast at hl
    have hu : (planarEulerRightIndex T n t:ℝ)≤t.1/planarEulerMesh T n+1 := by
      dsimp [planarEulerRightIndex]; linarith
    have hmul := mul_le_mul_of_nonneg_right hu hh.le
    rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at hmul
    exact hmul

def planarEulerRightTime (T : ℝ) (hT : 0<T)
    (n : ℕ) (t : Icc (0:ℝ) T) : Icc (0:ℝ) T :=
  ⟨(planarEulerRightIndex T n t:ℝ)*planarEulerMesh T n,⟨
    mul_nonneg (Nat.cast_nonneg _) (planarEulerMesh_pos T hT n).le,by
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (planarEulerRightIndex_bounds T hT n t).1)
        (planarEulerMesh_pos T hT n).le).trans_eq (planarEulerMesh_covers T n)⟩⟩

theorem planarEulerRightTime_error (T : ℝ) (hT : 0<T)
    (n : ℕ) (t : Icc (0:ℝ) T) :
    0≤(planarEulerRightTime T hT n t).1-t.1 ∧
    (planarEulerRightTime T hT n t).1-t.1≤planarEulerMesh T n := by
  have hb := planarEulerRightIndex_bounds T hT n t
  exact ⟨sub_nonneg.mpr hb.2.1,by dsimp [planarEulerRightTime]; linarith [hb.2.2]⟩

theorem planarEulerRightTime_tendsto (T : ℝ) (hT : 0<T)
    (t : Icc (0:ℝ) T) :
    Tendsto (fun n=>planarEulerRightTime T hT n t) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  have hz : Tendsto (fun n=>(planarEulerRightTime T hT n t).1-t.1) atTop (𝓝 0) :=
    squeeze_zero (fun n=>(planarEulerRightTime_error T hT n t).1)
      (fun n=>(planarEulerRightTime_error T hT n t).2) (planarEulerMesh_tendsto_zero T)
  simpa using hz.add_const t.1

end
end LSV
