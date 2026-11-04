import LSV.ConditionalDifferentiation

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV

/-- Local compact Leibniz rule. Continuity and derivative bounds are only
needed on a rectangle containing the time of differentiation. In particular
a positive density need not be extended positively outside its time domain. -/
theorem hasDerivAt_integral_Icc_local
    (F Fx : ℝ → ℝ → ℝ) (a b l r t : ℝ) (hlt : l < t) (htr : t < r)
    (hc : ContinuousOn (Function.uncurry F) (Icc l r ×ˢ Icc a b))
    (hcx : ContinuousOn (Function.uncurry Fx) (Icc l r ×ˢ Icc a b))
    (hd : ∀ s ∈ Icc l r, ∀ y ∈ Icc a b,
      HasDerivAt (fun u => F u y) (Fx s y) s) :
    HasDerivAt (fun s => ∫ y in Icc a b, F s y)
      (∫ y in Icc a b, Fx t y) t := by
  have hs : Icc l r ∈ 𝓝 t := Icc_mem_nhds hlt htr
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcx
  have hFy (s : ℝ) (hs : s ∈ Icc l r) : ContinuousOn (F s) (Icc a b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hs,hy⟩)
  have hFxy : ContinuousOn (Fx t) (Icc a b) :=
    hcx.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨⟨hlt.le,htr.le⟩,hy⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc a b)) (bound := fun _ => C) hs
    (Filter.Eventually.mono hs (fun s hs => (hFy s hs).aestronglyMeasurable measurableSet_Icc))
    ((hFy t ⟨hlt.le,htr.le⟩).integrableOn_compact isCompact_Icc)
    (hFxy.aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy s hs => hC (s,y) ⟨hs,hy⟩))
    (integrable_const C)
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy s hs => hd s hs y hy))).2

end LSV
