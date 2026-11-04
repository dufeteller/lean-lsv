import LSV.Classical.CenteredWeakCutoff

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- Translation and an interior bounded cutoff preserve space-time L1,
with an explicit bound independent of the cell dimensions. -/
theorem centered_cutoff_spaceTime_L1 (μ : Measure ℝ) [SFinite μ]
    (Lx Ly : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p (μ.prod (rectangleMeasure Lx Ly)))
    (χ : ℝ×ℝ→ℝ) (hχ : Measurable χ) (B : ℝ) (hB : 0≤B)
    (hbχ : ∀ z,|χ z|≤B)
    (hsχ : ∀ z,χ z≠0→z+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly) :
    Integrable (fun w : ℝ×(ℝ×ℝ)=>χ w.2*p (w.1,w.2+(Lx/2,Ly/2))) (μ.prod volume) ∧
    (∫ w : ℝ×(ℝ×ℝ),|χ w.2*p (w.1,w.2+(Lx/2,Ly/2))| ∂μ.prod volume)≤
      B*(∫ w,|p w| ∂μ.prod (rectangleMeasure Lx Ly)) := by
  let c : ℝ×ℝ:=(Lx/2,Ly/2)
  let C : Set (ℝ×(ℝ×ℝ)):=univ ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let ν : Measure (ℝ×(ℝ×ℝ)):=μ.prod volume
  have hC : MeasurableSet C:=MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hbase : ν.restrict C=μ.prod (rectangleMeasure Lx Ly) := by
    dsimp only [ν,C]
    rw [←Measure.prod_restrict,Measure.restrict_univ]
    exact congrArg (fun m=>μ.prod m) (Measure.prod_restrict _ _).symm
  let Q : ℝ×(ℝ×ℝ)→ℝ:=fun w=>p w*χ (w.2+ -c)
  have hmχ : Measurable (fun w : ℝ×(ℝ×ℝ)=>χ (w.2+ -c)):=
    hχ.comp (measurable_snd.add_const _)
  have hQ : Integrable Q (μ.prod (rectangleMeasure Lx Ly)):=
    hp.mul_bdd hmχ.aestronglyMeasurable (ae_of_all _ (fun w=>by
      simpa only [Real.norm_eq_abs] using hbχ (w.2+ -c)))
  have hPI : Integrable (C.indicator p) ν:=
    (integrable_indicator_iff hC).mpr (by
      change Integrable p (ν.restrict C)
      rw [hbase]
      exact hp)
  have hQI : Integrable (C.indicator Q) ν:=
    (integrable_indicator_iff hC).mpr (by
      change Integrable Q (ν.restrict C)
      rw [hbase]
      exact hQ)
  have hbound : (∫ w,|C.indicator Q w| ∂ν)≤B*(∫ w,|C.indicator p w| ∂ν) := by
    have hh:=integral_mono hQI.abs (hPI.abs.const_mul B) (fun w=>by
      by_cases hw : w∈C
      · rw [indicator_of_mem hw,indicator_of_mem hw]
        change |p w*χ (w.2+ -c)|≤B*|p w|
        rw [abs_mul,mul_comm B]
        exact mul_le_mul_of_nonneg_left (hbχ _) (abs_nonneg _)
      · simp only [indicator_of_notMem hw,abs_zero,mul_zero,le_refl])
    simpa only [integral_const_mul] using hh
  have hnorm : (∫ w,|C.indicator p w| ∂ν)=∫ w,|p w| ∂μ.prod (rectangleMeasure Lx Ly) := by
    have he : (fun w=>|C.indicator p w|)=C.indicator (fun w=>|p w|) := by
      funext w
      by_cases hw : w∈C
      · simp only [indicator_of_mem hw]
      · simp only [indicator_of_notMem hw,abs_zero]
    rw [he,integral_indicator hC,hbase]
  have hmp : MeasurePreserving (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)) ν ν:=
    (MeasurePreserving.id μ).prod (measurePreserving_add_right volume c)
  have hemb : MeasurableEmbedding (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2+c)):=
    MeasurableEmbedding.id.prodMap (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have he : (fun w : ℝ×(ℝ×ℝ)=>C.indicator Q (w.1,w.2+c))=
      fun w : ℝ×(ℝ×ℝ)=>χ w.2*p (w.1,w.2+c) := by
    funext w
    by_cases hw : w.2+c∈Icc 0 Lx ×ˢ Icc 0 Ly
    · rw [indicator_of_mem (show (w.1,w.2+c)∈C from ⟨mem_univ _,hw⟩)]
      dsimp only [Q]
      rw [add_neg_cancel_right,mul_comm]
    · rw [indicator_of_notMem (show (w.1,w.2+c)∉C from fun h=>hw h.2)]
      have hz : χ w.2=0:=by by_contra hn; exact hw (hsχ _ hn)
      rw [hz,zero_mul]
  have hshift:=(hmp.integrable_comp_emb hemb).mpr hQI
  change Integrable (fun w : ℝ×(ℝ×ℝ)=>C.indicator Q (w.1,w.2+c)) ν at hshift
  rw [he] at hshift
  refine ⟨hshift,?_⟩
  have hi:=hmp.integral_comp hemb (fun w=>|C.indicator Q w|)
  have heabs : (fun w : ℝ×(ℝ×ℝ)=>|C.indicator Q (w.1,w.2+c)|)=
      fun w : ℝ×(ℝ×ℝ)=>|χ w.2*p (w.1,w.2+c)|:=by
    funext w
    rw [congrFun he w]
  change (∫ w,|C.indicator Q (w.1,w.2+c)| ∂ν)=_ at hi
  rw [heabs] at hi
  rw [hnorm,←hi] at hbound
  exact hbound

end
end LSV
