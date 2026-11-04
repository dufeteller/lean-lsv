import LSV.BVRepresentativeUniqueness

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Interior overlap compatibility uses the SAME L1 entropy class. -/
theorem entropy_BV_overlap (E F G : ℝ → ℝ) (a b u v x : ℝ)
    (hx : x∈Ioo a b) (hy : x∈Ioo u v)
    (hF : E =ᵐ[volume.restrict (Icc a b)] F)
    (hG : E =ᵐ[volume.restrict (Icc u v)] G)
    (hrF : ContinuousWithinAt F (Ici x) x)
    (hrG : ContinuousWithinAt G (Ici x) x) : F x=G x := by
  have hsF : Icc (max a u) (min b v) ⊆ Icc a b := by
    intro y hy; exact ⟨(le_max_left _ _).trans hy.1,hy.2.trans (min_le_left _ _)⟩
  have hsG : Icc (max a u) (min b v) ⊆ Icc u v := by
    intro y hy; exact ⟨(le_max_right _ _).trans hy.1,hy.2.trans (min_le_right _ _)⟩
  have heF : E =ᵐ[volume.restrict (Icc (max a u) (min b v))] F :=
    ae_restrict_of_ae_restrict_of_subset hsF hF
  have heG : E =ᵐ[volume.restrict (Icc (max a u) (min b v))] G :=
    ae_restrict_of_ae_restrict_of_subset hsG hG
  exact right_continuous_representative_unique F G (max a u) (min b v) x
    ⟨max_le hx.1.le hy.1.le,lt_min hx.2 hy.2⟩
    (heF.symm.trans heG) hrF hrG

/-- Gluing countably many local BV representatives produces ONE representative
on the whole open interval, with the energy increments at all interior pairs. -/
theorem glue_entropy_BV_atlas (E D : ℝ → ℝ) (l r : ℝ)
    (a b : ℕ → ℝ) (F : ℕ → ℝ → ℝ)
    (hcover : ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t →
      ∃ n, a n<s ∧ t<b n)
    (hF : ∀ n, E =ᵐ[volume.restrict (Icc (a n) (b n))] F n)
    (hBV : ∀ n, BoundedVariationOn (F n) (Icc (a n) (b n)))
    (hr : ∀ n t, t∈Icc (a n) (b n) → ContinuousWithinAt (F n) (Ici t) t)
    (hi : ∀ n, ∀ s∈Icc (a n) (b n), ∀ t∈Icc (a n) (b n), s≤t →
      F n t-F n s ≤ ∫ x in s..t, D x) :
    ∃ H : ℝ → ℝ, E =ᵐ[volume.restrict (Ioo l r)] H ∧
      LocallyBoundedVariationOn H (Ioo l r) ∧
      (∀ t∈Ioo l r, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t → H t-H s ≤ ∫ x in s..t, D x) := by
  have hc : ∀ x∈Ioo l r, ∃ n, x∈Ioo (a n) (b n) := by
    intro x hx
    obtain ⟨n,hn⟩ := hcover x hx x hx le_rfl
    exact ⟨n,hn⟩
  have hc0 := hc
  choose k hk using hc0
  let H := fun x => if hx : x∈Ioo l r then F (k x hx) x else 0
  have hlocal : ∀ n x, x∈Ioo l r → x∈Ioo (a n) (b n) → H x=F n x := by
    intro n x hx hn
    have hkn := hk x hx
    dsimp [H]; rw [dif_pos hx]
    exact entropy_BV_overlap E (F (k x hx)) (F n) _ _ _ _ x hkn hn
      (hF _) (hF _) (hr _ _ ⟨hkn.1.le,hkn.2.le⟩) (hr _ _ ⟨hn.1.le,hn.2.le⟩)
  refine ⟨H,?_,?_,?_,?_⟩
  · have hall : ∀ᵐ x, ∀ n, x∈Icc (a n) (b n) → E x=F n x := by
      rw [ae_all_iff]
      intro n
      exact ae_imp_of_ae_restrict (hF n)
    filter_upwards [ae_restrict_of_ae hall,ae_restrict_mem measurableSet_Ioo] with x hh hx
    obtain ⟨n,hn⟩ := hc x hx
    exact (hh n ⟨hn.1.le,hn.2.le⟩).trans (hlocal n x hx hn).symm
  · intro s t hs ht
    by_cases hst : s≤t
    · obtain ⟨n,hn⟩ := hcover s hs t ht hst
      have hsub : Ioo l r ∩ Icc s t ⊆ Icc (a n) (b n) := by
        intro x hx; exact ⟨hn.1.le.trans hx.2.1,hx.2.2.trans hn.2.le⟩
      have heq : EqOn H (F n) (Ioo l r ∩ Icc s t) := by
        intro x hx
        exact hlocal n x hx.1 ⟨hn.1.trans_le hx.2.1,hx.2.2.trans_lt hn.2⟩
      change eVariationOn H (Ioo l r ∩ Icc s t) ≠ ⊤
      rw [eVariationOn.eq_of_eqOn heq]
      exact (hBV n).mono hsub
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hst)]
  · intro x hx
    obtain ⟨n,hn⟩ := hc x hx
    have heq : H =ᶠ[𝓝 x] F n := by
      filter_upwards [(isOpen_Ioo.mem_nhds hx),(isOpen_Ioo.mem_nhds hn)] with y hy hy'
      exact hlocal n y hy hy'
    exact (hr n x ⟨hn.1.le,hn.2.le⟩).congr_of_eventuallyEq (heq.filter_mono inf_le_left) (hlocal n x hx hn)
  · intro s hs t ht hst
    obtain ⟨n,hn⟩ := hcover s hs t ht hst
    rw [hlocal n s hs ⟨hn.1,hst.trans_lt hn.2⟩,
      hlocal n t ht ⟨hn.1.trans_le hst,hn.2⟩]
    exact hi n s ⟨hn.1.le,hst.trans hn.2.le⟩ t ⟨hn.1.le.trans hst,hn.2.le⟩ hst
end
end LSV
