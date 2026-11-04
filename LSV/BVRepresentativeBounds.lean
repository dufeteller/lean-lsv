import LSV.GlobalEnergyBV

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An a.e. lower entropy bound passes to the right-continuous representative
at EVERY interior time. No pointwise lower bound is added as a hypothesis. -/
theorem right_continuous_lower_of_ae (H : ℝ → ℝ) (a b m x : ℝ)
    (hx : x∈Ioo a b) (hr : ContinuousWithinAt H (Ici x) x)
    (hl : ∀ᵐ t ∂volume.restrict (Ioo a b), m≤H t) : m≤H x := by
  by_contra hn
  have hm : H x<m := lt_of_not_ge hn
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hr (m-H x) (by linarith)
  let d := min δ (b-x)
  have hd0 : 0<d := lt_min hδ (sub_pos.mpr hx.2)
  have hsub : Ioo x (x+d) ⊆ Ioo a b := by
    intro t ht
    exact ⟨hx.1.trans ht.1,by have hh := min_le_right δ (b-x); dsimp [d] at ht; linarith [ht.2]⟩
  have hp : (volume : Measure ℝ) (Ioo x (x+d)) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨t,ht,hmt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae_restrict_of_subset hsub hl)
  have hdist : dist t x<δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
    have hh := min_le_left δ (b-x)
    dsimp [d] at ht; linarith [ht.2]
  have hh := hd ht.1.le hdist
  rw [Real.dist_eq] at hh
  have hu := (abs_lt.mp hh).2
  linarith

/-- Finite terminal trace and all-time terminal energy increments from an
a.e. lower bound of the original entropy, not a pointwise bound of H. -/
theorem global_entropy_terminal_trace_of_ae_bound (E H D : ℝ → ℝ)
    (l a T m : ℝ) (hla : l<a) (haT : a<T)
    (he : E =ᵐ[volume.restrict (Ioo l T)] H)
    (hl : ∀ᵐ t ∂volume.restrict (Ioo l T), m≤E t)
    (hr : ∀ t∈Ioo l T, ContinuousWithinAt H (Ici t) t)
    (hD : IntervalIntegrable D volume a T)
    (hi : ∀ s∈Ioo l T, ∀ t∈Ioo l T, s≤t →
      H t-H s≤∫ x in s..t, D x) :
    ∃ hT : ℝ, Tendsto H (𝓝[<] T) (𝓝 hT) ∧
      (∀ s∈Ioo a T, hT-H s≤∫ x in s..T, D x) := by
  have hlH : ∀ᵐ t ∂volume.restrict (Ioo l T), m≤H t := by
    filter_upwards [he,hl] with t ht hb
    rwa [← ht]
  apply entropy_terminal_finite_trace H D a T m haT hD
  · intro t ht
    have htl : t∈Ioo l T := ⟨hla.trans ht.1,ht.2⟩
    exact right_continuous_lower_of_ae H l T m t htl (hr t htl) hlH
  · intro s hs t ht hst
    exact hi s ⟨hla.trans hs.1,hs.2⟩ t ⟨hla.trans ht.1,ht.2⟩ hst
end
end LSV
