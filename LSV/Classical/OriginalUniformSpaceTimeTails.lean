import LSV.Classical.OriginalUniformDensityTails

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

private theorem real_pair_closedBall (R : ℝ) :
    Metric.closedBall (0 : ℝ × ℝ) R=Icc (-R) R ×ˢ Icc (-R) R := by
  ext z
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
    max_le_iff,abs_le,mem_prod,mem_Icc]

namespace OriginalLSVCoefficientValues

/-- Tightness on the common space-time cylinder, including the initial
boundary. Small-time mass is its length, so no initial entropy or price
moment is required. The same family is used for every compact cylinder. -/
theorem periodicEntropyFamily_uniform_space_time_tail
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) :
    let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
    let μ:=(compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))
    ∃ δ : ℝ,0<δ ∧ δ<d.T ∧ ∃ R : ℝ,0<R ∧ ∀ n : ℕ,
      (∫ w in (Icc δ d.T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R)ᶜ,
        |(F.systems n).centeredDensity (F.limit n) w| ∂μ)≤ε := by
  intro F μ
  let δ:=min (d.T/2) (ε/2)
  have hδ : 0<δ:=lt_min (by positivity) (by positivity)
  have hδT : δ<d.T:=(min_le_left _ _).trans_lt (by linarith)
  have hδε : δ≤ε/2:=min_le_right _ _
  obtain ⟨R,hR,htail⟩ := d.periodicEntropyFamily_uniform_centered_density_tail
    hT lam hlam μ₀ hi₀ (ε/(2*d.T)) (by positivity)
  refine ⟨δ,hδ,hδT,R,hR,?_⟩
  intro n
  let S:=F.systems n
  let L:=F.limit n
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let f : ℝ × (ℝ × ℝ)→ℝ:=fun w=>|S.centeredDensity L w|
  let A : Set (ℝ × (ℝ × ℝ)):=Icc δ d.T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R
  let E : Set (ℝ × (ℝ × ℝ)):=Icc 0 δ ×ˢ univ
  let B : Set (ℝ × (ℝ × ℝ)):=univ ×ˢ (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ
  have hA : MeasurableSet A:=measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hE : MeasurableSet E:=measurableSet_Icc.prod MeasurableSet.univ
  have hB : MeasurableSet B:=MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet.compl
  have hi : Integrable f μ:= (S.centeredDensity_integrable_nonnegative L).1.abs.mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hif : ∀ w,0≤f w:=fun w=>abs_nonneg _
  have hdom : ∀ᵐ w ∂μ,Aᶜ.indicator f w≤E.indicator f w+B.indicator f w := by
    have ht : ∀ᵐ w ∂μ,w.1∈Icc 0 d.T:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [ht] with w ht
    have hnE : 0≤E.indicator f w:=by
      by_cases he:w∈E <;> simp [he,hif]
    have hnB : 0≤B.indicator f w:=by
      by_cases hb:w∈B <;> simp [hb,hif]
    by_cases ha:w∈A
    · rw [indicator_of_notMem (show w∉Aᶜ from fun hw=>hw ha)]
      exact add_nonneg hnE hnB
    · by_cases he:w∈E
      · rw [indicator_of_mem (show w∈Aᶜ from ha),indicator_of_mem he]
        exact le_add_of_nonneg_right hnB
      · have hb : w∈B := by
          refine ⟨mem_univ _,?_⟩
          intro hz
          apply ha
          refine ⟨⟨?_,ht.2⟩,hz⟩
          by_contra hδt
          apply he
          exact ⟨⟨ht.1,(lt_of_not_ge hδt).le⟩,mem_univ _⟩
        rw [indicator_of_mem (show w∈Aᶜ from ha),indicator_of_notMem he,indicator_of_mem hb,zero_add]
  have hcmp:=integral_mono_ae (hi.indicator hA.compl) ((hi.indicator hE).add (hi.indicator hB)) hdom
  simp only [Pi.add_apply] at hcmp
  rw [integral_indicator hA.compl,integral_add (hi.indicator hE) (hi.indicator hB)] at hcmp
  have hEarly : (∫ w,E.indicator f w ∂μ)=δ := by
    rw [integral_indicator hE]
    change (∫ w,f w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))).restrict
      (Icc 0 δ ×ˢ univ))=δ
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    change (∫ w,f w ∂((volume.restrict (Icc 0 d.T)).restrict (Icc 0 δ)).prod volume)=δ
    rw [Measure.restrict_restrict_of_subset (show Icc 0 δ⊆Icc 0 d.T from
      fun t ht=>⟨ht.1,ht.2.trans hδT.le⟩)]
    have hie : Integrable f ((volume.restrict (Icc 0 δ)).prod (volume : Measure (ℝ × ℝ))):=
      hi.mono_measure (Measure.prod_mono (Measure.restrict_mono
        (show Icc 0 δ⊆Icc 0 d.T from fun t ht=>⟨ht.1,ht.2.trans hδT.le⟩) le_rfl) le_rfl)
    rw [integral_prod _ hie]
    simpa only [sub_zero] using S.centeredDensity_time_slab_mass hg L 0 δ le_rfl hδ.le hδT.le
  have hSpace : (∫ w,B.indicator f w ∂μ)≤ε/2 := by
    rw [integral_indicator hB]
    change (∫ w,f w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ × ℝ))).restrict
      (univ ×ˢ (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ))≤ε/2
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    have his : Integrable f ((compactTimeMeasure d.T).prod
        ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ)):=
      hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [integral_prod _ his,real_pair_closedBall]
    have hb:=(htail n).2
    have he : d.T*(ε/(2*d.T))=ε/2:=by field_simp [hT.ne']
    exact hb.trans_eq he
  exact hcmp.trans (by rw [hEarly];linarith [hSpace])

end OriginalLSVCoefficientValues
end
end LSV
