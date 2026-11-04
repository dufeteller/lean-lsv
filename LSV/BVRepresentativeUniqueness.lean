import LSV.DistributionEntropyBV

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Right-continuous representatives of the same L1 class agree before the
right endpoint. Thus the local representatives agree on interior overlaps. -/
theorem right_continuous_representative_unique
    (f g : ℝ → ℝ) (a b x : ℝ) (hx : x∈Ico a b)
    (he : f =ᵐ[volume.restrict (Icc a b)] g)
    (hf : ContinuousWithinAt f (Ici x) x)
    (hg : ContinuousWithinAt g (Ici x) x) : f x=g x := by
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δf,hδf,hfδ⟩ := Metric.continuousWithinAt_iff.mp hf (ε/2) (by linarith)
  obtain ⟨δg,hδg,hgδ⟩ := Metric.continuousWithinAt_iff.mp hg (ε/2) (by linarith)
  let δ := min δf (min δg (b-x))
  have hδ : 0<δ := lt_min hδf (lt_min hδg (sub_pos.mpr hx.2))
  have hpos : (volume : Measure ℝ) (Ioo x (x+δ)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hsub : Ioo x (x+δ) ⊆ Icc a b := by
    intro y hy
    have hd := min_le_right δf (min δg (b-x))
    have hd' := min_le_right δg (b-x)
    exact ⟨hx.1.trans hy.1.le,by dsimp [δ] at hy; linarith [hy.2]⟩
  obtain ⟨y,hy,hey⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae_restrict_of_subset hsub he)
  have hdist : dist y x<δ := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
  have hfy := hfδ (show y∈Ici x from hy.1.le) (hdist.trans_le (min_le_left _ _))
  have hgy := hgδ (show y∈Ici x from hy.1.le)
    (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hh := dist_triangle (f x) (f y) (g x)
  rw [dist_comm (f x) (f y),hey] at hh
  rw [hey] at hfy
  linarith
end
end LSV
