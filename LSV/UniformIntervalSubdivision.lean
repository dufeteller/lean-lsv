import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A uniform subdivision of an arbitrary interval in the finite time horizon,
held at its right endpoint after the last cell. -/
def uniformIntervalSubdivision {T : ℝ} (s t : Icc (0:ℝ) T)
    (hst : s≤t) (n k : ℕ) : Icc (0:ℝ) T :=
  ⟨s.1+(min k (n+1):ℕ)*( (t.1-s.1)/((n:ℝ)+1)), by
    have hh : 0≤(t.1-s.1)/((n:ℝ)+1) := div_nonneg (sub_nonneg.mpr hst) (by positivity)
    have he : ((n:ℝ)+1)*((t.1-s.1)/((n:ℝ)+1))=t.1-s.1 := by field_simp
    have hk : ((min k (n+1):ℕ):ℝ)≤(n:ℝ)+1 := by exact_mod_cast Nat.min_le_right k (n+1)
    have hb := mul_le_mul_of_nonneg_right hk hh
    rw [he] at hb
    constructor
    · exact s.2.1.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh))
    · linarith [t.2.2]⟩

theorem uniformIntervalSubdivision_value {T : ℝ} (s t : Icc (0:ℝ) T)
    (hst : s≤t) (n k : ℕ) (hk : k≤n+1) :
    (uniformIntervalSubdivision s t hst n k).1=
      s.1+(k:ℝ)*((t.1-s.1)/((n:ℝ)+1)) := by
  simp only [uniformIntervalSubdivision,Nat.min_eq_left hk]

theorem uniformIntervalSubdivision_zero {T : ℝ} (s t : Icc (0:ℝ) T)
    (hst : s≤t) (n : ℕ) : uniformIntervalSubdivision s t hst n 0=s := by
  apply Subtype.ext
  simp [uniformIntervalSubdivision]

theorem uniformIntervalSubdivision_end {T : ℝ} (s t : Icc (0:ℝ) T)
    (hst : s≤t) (n : ℕ) : uniformIntervalSubdivision s t hst n (n+1)=t := by
  apply Subtype.ext
  rw [uniformIntervalSubdivision_value s t hst n _ le_rfl]
  push_cast
  field_simp
  ring

theorem uniformIntervalSubdivision_monotone {T : ℝ} (s t : Icc (0:ℝ) T)
    (hst : s≤t) (n : ℕ) : Monotone (uniformIntervalSubdivision s t hst n) := by
  intro j k hjk
  change s.1+_≤s.1+_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast min_le_min_right (n+1) hjk)
    (div_nonneg (sub_nonneg.mpr hst) (by positivity)))

theorem uniformIntervalSubdivision_cell {T : ℝ} (s t : Icc (0:ℝ) T)
    (hst : s≤t) (n k : ℕ) (hk : k<n+1) :
    (uniformIntervalSubdivision s t hst n (k+1)).1-
      (uniformIntervalSubdivision s t hst n k).1=(t.1-s.1)/((n:ℝ)+1) := by
  rw [uniformIntervalSubdivision_value s t hst n _ (by omega),
    uniformIntervalSubdivision_value s t hst n _ hk.le]
  push_cast
  ring

end
end LSV
