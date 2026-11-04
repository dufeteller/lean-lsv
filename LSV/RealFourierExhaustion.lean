import LSV.TrajectoryMomentInterpolant

open MeasureTheory Set Filter
open scoped ContDiff
namespace LSV
noncomputable section

/-- Every mode in the frequency box is an actual generator of the finite
space. This does not postulate Fourier independence or test density. -/
theorem realFourierMode_mem_box (Lx Ly : ℝ) (m : ℕ) (nx ny : ℤ) (sine : Bool)
    (hnx0 : -(m:ℤ) ≤ nx) (hnx1 : nx ≤ (m:ℤ)) (hny0 : 1 ≤ ny) (hny1 : ny ≤ (m:ℤ)) :
    realFourierMode Lx Ly nx ny sine ∈ finiteEntropySpan (realFourierGenerators Lx Ly m) := by
  have hix : (nx+(m:ℤ)).toNat < 2*m+1 := by omega
  have hiy : (ny-1).toNat < m := by omega
  let i : RealFourierIndex m := (⟨(nx+(m:ℤ)).toNat,hix⟩,⟨(ny-1).toNat,hiy⟩,sine)
  have hx : ((i.1.val:ℤ)-(m:ℤ))=nx := by dsimp [i]; omega
  have hy : ((i.2.1.val:ℤ)+1)=ny := by dsimp [i]; omega
  have he : realFourierGenerators Lx Ly m i=realFourierMode Lx Ly nx ny sine := by
    dsimp [realFourierGenerators]
    rw [hx,hy]
  rw [← he]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- The concrete frequency boxes are nested even though their generated
bases and coefficient ranks need not be identified. -/
theorem realFourierSpans_mono (Lx Ly : ℝ) :
    Monotone (fun m => finiteEntropySpan (realFourierGenerators Lx Ly m)) := by
  intro m n hmn
  apply Submodule.span_le.mpr
  rintro f ⟨i,rfl⟩
  change realFourierMode Lx Ly ((i.1.val:ℤ)-(m:ℤ)) ((i.2.1.val:ℤ)+1) i.2.2 ∈ _
  have hx := i.1.isLt
  have hy := i.2.1.isLt
  apply realFourierMode_mem_box <;> omega

/-- Negating both frequencies gives the same cosine or the opposite sine.
Thus the positive factor-frequency convention loses no real Fourier test. -/
theorem realFourierMode_neg_frequencies (Lx Ly : ℝ) (nx ny : ℤ) (sine : Bool) :
    realFourierMode Lx Ly (-nx) (-ny) sine=
      (if sine then -(realFourierMode Lx Ly nx ny sine) else realFourierMode Lx Ly nx ny sine) := by
  have he : realFourierPhase Lx Ly (-nx) (-ny)=(fun w => -(realFourierPhase Lx Ly nx ny w)) := by
    funext w
    dsimp [realFourierPhase]
    simp only [Int.cast_neg]
    ring
  cases sine with
  | false =>
    funext w
    change Real.cos (realFourierPhase Lx Ly (-nx) (-ny) w)=Real.cos (realFourierPhase Lx Ly nx ny w)
    rw [show realFourierPhase Lx Ly (-nx) (-ny) w= -realFourierPhase Lx Ly nx ny w from congrFun he w,Real.cos_neg]
  | true =>
    funext w
    change Real.sin (realFourierPhase Lx Ly (-nx) (-ny) w)= -Real.sin (realFourierPhase Lx Ly nx ny w)
    rw [show realFourierPhase Lx Ly (-nx) (-ny) w= -realFourierPhase Lx Ly nx ny w from congrFun he w,Real.sin_neg]

/-- Every fixed non-scalar Fourier mode occurs in all sufficiently large
actual spaces used by the construction. -/
theorem realFourierMode_eventually_mem (Lx Ly : ℝ) (nx ny : ℤ) (hny : ny ≠ 0) (sine : Bool) :
    ∀ᶠ m : ℕ in atTop, realFourierMode Lx Ly nx ny sine ∈
      finiteEntropySpan (realFourierGenerators Lx Ly m) := by
  let M : ℕ := nx.natAbs+ny.natAbs+1
  have hx1 : nx ≤ (nx.natAbs:ℤ) := Int.le_natAbs
  have hx0 : -(nx.natAbs:ℤ) ≤ nx := by
    have hh : -nx ≤ ((-nx).natAbs:ℤ) := Int.le_natAbs
    simp only [Int.natAbs_neg] at hh
    omega
  have hy1 : ny ≤ (ny.natAbs:ℤ) := Int.le_natAbs
  have hy0 : -(ny.natAbs:ℤ) ≤ ny := by
    have hh : -ny ≤ ((-ny).natAbs:ℤ) := Int.le_natAbs
    simp only [Int.natAbs_neg] at hh
    omega
  filter_upwards [eventually_ge_atTop M] with m hm
  by_cases hp : 0 < ny
  · apply realFourierMode_mem_box <;> dsimp [M] at hm <;> omega
  · have hn : 0 < -ny := by omega
    have hmem : realFourierMode Lx Ly (-nx) (-ny) sine ∈
        finiteEntropySpan (realFourierGenerators Lx Ly m) := by
      apply realFourierMode_mem_box <;> dsimp [M] at hm <;> omega
    have he := realFourierMode_neg_frequencies Lx Ly nx ny sine
    cases sine with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at he
      rw [he] at hmem
      exact hmem
    | true =>
      simp only [ite_true] at he
      rw [he] at hmem
      have hneg : -realFourierMode Lx Ly nx ny true ∈ finiteEntropySpan (realFourierGenerators Lx Ly m) := hmem
      simpa only [neg_neg] using (finiteEntropySpan (realFourierGenerators Lx Ly m)).neg_mem hneg
end
end LSV
