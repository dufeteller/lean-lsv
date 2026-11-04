import LSV.GlobalEntropyCorrection
import Mathlib.Topology.Piecewise

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Assigning the derived final trace extends the all-pairs integrated
inequality to the terminal endpoint. No arbitrary terminal entropy is used. -/
theorem entropy_terminal_extension_increments (H D : ℝ → ℝ) (a T hT : ℝ)
    (hi : ∀ s∈Ioo a T, ∀ t∈Ioo a T, s≤t → H t-H s≤∫ x in s..t, D x)
    (hterm : ∀ s∈Ioo a T, hT-H s≤∫ x in s..T, D x) :
    ∀ s∈Ioc a T, ∀ t∈Ioc a T, s≤t →
      Function.update H T hT t-Function.update H T hT s ≤ ∫ x in s..t, D x := by
  classical
  intro s hs t ht hst
  by_cases hsT : s=T
  · have htT : t=T := le_antisymm ht.2 (hsT ▸ hst)
    subst s; subst t; simp
  · have hs' : s∈Ioo a T := ⟨hs.1,lt_of_le_of_ne hs.2 hsT⟩
    by_cases htT : t=T
    · subst t
      simpa only [Function.update_self,Function.update_of_ne hsT] using hterm s hs'
    · have ht' : t∈Ioo a T := ⟨ht.1,lt_of_le_of_ne ht.2 htT⟩
      simpa only [Function.update_of_ne hsT,Function.update_of_ne htT] using hi s hs' t ht' hst

/-- The terminal extension is continuous from the left by the derived trace,
without requiring continuity of the entropy elsewhere. -/
theorem entropy_terminal_extension_left_continuous (H : ℝ → ℝ) (T hT : ℝ)
    (hlim : Tendsto H (𝓝[<] T) (𝓝 hT)) :
    ContinuousWithinAt (Function.update H T hT) (Iic T) T := by
  classical
  rw [continuousWithinAt_update_same]
  have he : Iic T \ {T} = Iio T := by ext x; simp only [mem_diff,mem_Iic,mem_singleton_iff,mem_Iio]; exact lt_iff_le_and_ne.symm
  rw [he]
  exact hlim

/-- An antitone real field on a closed interval has finite variation. -/
theorem scalar_antitoneOn_Icc_BV (F : ℝ → ℝ) (a b : ℝ) (hab : a≤b)
    (hm : AntitoneOn F (Icc a b)) : BoundedVariationOn F (Icc a b) := by
  have hn : MonotoneOn (fun t => -F t) (Icc a b) := fun _ hs _ ht hst => neg_le_neg (hm hs ht hst)
  have hb := hn.locallyBoundedVariationOn a b ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
  simp only [inter_self] at hb
  have hL : LipschitzWith 1 (fun x : ℝ => -x) := LipschitzWith.id.neg
  simpa only [Function.comp_def,neg_neg] using hL.comp_boundedVariationOn hb

/-- The derived terminal-trace extension is BV on every [s,T], s>a.
This closes the final endpoint, without asserting finite BV at time zero. -/
theorem entropy_terminal_extension_BV (H D : ℝ → ℝ) (a s T hT : ℝ)
    (has : a<s) (hsT : s≤T) (hD : IntervalIntegrable D volume a T)
    (hi : ∀ x∈Ioo a T, ∀ y∈Ioo a T, x≤y → H y-H x≤∫ t in x..y, D t)
    (hterm : ∀ x∈Ioo a T, hT-H x≤∫ t in x..T, D t) :
    BoundedVariationOn (Function.update H T hT) (Icc s T) := by
  classical
  let U := Function.update H T hT
  let P := fun t => ∫ x in s..t, D x
  have haT : a≤T := has.le.trans hsT
  have hsu : s∈uIcc a T := by rw [uIcc_of_le haT]; exact ⟨has.le,hsT⟩
  have hDs : IntervalIntegrable D volume s T :=
    hD.mono_set (uIcc_subset_uIcc_right hsu)
  have hs : s∈uIcc s T := by rw [uIcc_of_le hsT]; exact ⟨le_rfl,hsT⟩
  have hP := hDs.absolutelyContinuousOnInterval_intervalIntegral hs
  have hPB : BoundedVariationOn P (Icc s T) := by
    simpa only [uIcc_of_le hsT] using hP.boundedVariationOn
  have hm : AntitoneOn (fun t => U t-P t) (Icc s T) := by
    intro x hx y hy hxy
    have hxu : x∈uIcc s T := by simpa [uIcc_of_le hsT] using hx
    have hyu : y∈uIcc s T := by simpa [uIcc_of_le hsT] using hy
    have hd := intervalIntegral.integral_interval_sub_left
      (hDs.mono_set (uIcc_subset_uIcc_left hyu)) (hDs.mono_set (uIcc_subset_uIcc_left hxu))
    have he := entropy_terminal_extension_increments H D a T hT hi hterm
      x ⟨has.trans_le hx.1,hx.2⟩ y ⟨has.trans_le hy.1,hy.2⟩ hxy
    dsimp [U,P] at *
    linarith
  have hb := scalar_bv_add (fun t => U t-P t) P (Icc s T)
    (scalar_antitoneOn_Icc_BV _ s T hsT hm) hPB
  simpa only [sub_add_cancel] using hb

end
end LSV
