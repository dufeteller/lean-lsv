import LSV.GlobalDistributionBV
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- L1 forcing up to the final time and a lower entropy bound give a
FINITE final trace. The entropy itself need not be AC or continuous. -/
theorem entropy_terminal_finite_trace (H D : ℝ → ℝ) (a T m : ℝ)
    (haT : a<T) (hD : IntervalIntegrable D volume a T)
    (hlower : ∀ t∈Ioo a T, m≤H t)
    (hi : ∀ s∈Ioo a T, ∀ t∈Ioo a T, s≤t →
      H t-H s≤∫ x in s..t, D x) :
    ∃ hT : ℝ, Tendsto H (𝓝[<] T) (𝓝 hT) ∧
      (∀ s∈Ioo a T, hT-H s≤∫ x in s..T, D x) := by
  let P := fun t => ∫ x in a..t, D x
  let F := fun t => H t-P t
  have ha : a∈uIcc a T := by rw [uIcc_of_le haT.le]; exact ⟨le_rfl,haT.le⟩
  have hP := hD.absolutelyContinuousOnInterval_intervalIntegral ha
  have hPc : ContinuousOn P (Icc a T) := by simpa [uIcc_of_le haT.le] using hP.continuousOn
  have hPm : AntitoneOn F (Ioo a T) := by
    intro s hs t ht hst
    have hsu : s∈uIcc a T := by rw [uIcc_of_le haT.le]; exact ⟨hs.1.le,hs.2.le⟩
    have htu : t∈uIcc a T := by rw [uIcc_of_le haT.le]; exact ⟨ht.1.le,ht.2.le⟩
    have hd := intervalIntegral.integral_interval_sub_left
      (hD.mono_set (uIcc_subset_uIcc_left htu)) (hD.mono_set (uIcc_subset_uIcc_left hsu))
    have hh := hi s hs t ht hst
    dsimp [F,P]; linarith
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hPc
  have hFb : BddBelow (F '' Ioo a T) := by
    refine ⟨m-M,?_⟩
    rintro y ⟨t,ht,rfl⟩
    have hp : P t≤M := hM (mem_image_of_mem P ⟨ht.1.le,ht.2.le⟩)
    have hh := hlower t ht
    dsimp [F]; linarith
  let L := sInf (F '' Ioo a T)
  have hFlim : Tendsto F (𝓝[<] T) (𝓝 L) :=
    hPm.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr haT) hFb
  have hPlim : Tendsto P (𝓝[<] T) (𝓝 (P T)) := by
    have hc := hPc T ⟨haT.le,le_rfl⟩
    apply hc.mono_of_mem_nhdsWithin
    exact mem_of_superset (Ioo_mem_nhdsLT haT) Ioo_subset_Icc_self
  refine ⟨L+P T,?_,?_⟩
  · convert hFlim.add hPlim using 1
    funext t
    dsimp [F]; ring
  · intro s hs
    have hLs : L≤F s := csInf_le hFb (mem_image_of_mem F hs)
    have hsu : s∈uIcc a T := by rw [uIcc_of_le haT.le]; exact ⟨hs.1.le,hs.2.le⟩
    have hd := intervalIntegral.integral_interval_sub_left hD
      (hD.mono_set (uIcc_subset_uIcc_left hsu))
    dsimp [F,P] at hLs ⊢
    linarith

/-- Monotone corrected entropy always has extended-real endpoint traces.
In particular the initial entropy is allowed to tend to +infinity. -/
theorem corrected_entropy_extended_traces (F : ℝ → ℝ) (a T : ℝ)
    (haT : a<T) (hm : AntitoneOn F (Ioo a T)) :
    ∃ L R : EReal,
      Tendsto (fun t => (F t : EReal)) (𝓝[>] a) (𝓝 L) ∧
      Tendsto (fun t => (F t : EReal)) (𝓝[<] T) (𝓝 R) := by
  have he : AntitoneOn (fun t => (F t : EReal)) (Ioo a T) := by
    intro s hs t ht hst
    exact EReal.coe_le_coe_iff.mpr (hm hs ht hst)
  refine ⟨sSup ((fun t => (F t : EReal)) '' Ioo a T),
    sInf ((fun t => (F t : EReal)) '' Ioo a T),?_,?_⟩
  · exact he.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr haT) (OrderTop.bddAbove _)
  · exact he.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr haT) (OrderBot.bddBelow _)

/-- No finite initial entropy trace follows just from interior monotonicity. -/
theorem initial_entropy_trace_may_diverge :
    Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] (0:ℝ)) atTop :=
  tendsto_inv_nhdsGT_zero
end
end LSV
