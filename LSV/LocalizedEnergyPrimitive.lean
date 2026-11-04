import LSV.LocalizedEnergyStoppingTimes

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual energy primitive of a progressive field. This definition
requires no integrability in expectation. -/
def progressiveEnergy (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (t : Icc (0:ℝ) d.T) (ω : Ω) : ℝ :=
  ∫s in Ioc 0 t.1,(d.progressiveRealExtension hT U s ω)^2

theorem progressiveEnergy_adapted
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U) :
    StronglyAdapted ℱ (d.progressiveEnergy hT U) := by
  intro t
  let G:=fun s ω=>U (min (scalarTimeClamp d.T hT s) t) ω
  have hm : @Measurable (ℝ×Ω) (Iic t×Ω)
      ((inferInstance : MeasurableSpace ℝ).prod (ℱ t))
      ((inferInstance : MeasurableSpace (Iic t)).prod (ℱ t))
      (fun w=>(⟨min (scalarTimeClamp d.T hT w.1) t,by exact min_le_right (scalarTimeClamp d.T hT w.1) t⟩,w.2)) :=
    (((scalarTimeClamp d.T hT).measurable.comp measurable_fst).min measurable_const).subtype_mk.prodMk measurable_snd
  have hG : StronglyMeasurable[((inferInstance : MeasurableSpace ℝ).prod (ℱ t))]
      (fun w : ℝ×Ω=>(G w.1 w.2)^2) := ((hU t).comp_measurable hm).pow 2
  letI : MeasurableSpace Ω:=ℱ t
  have hi : StronglyMeasurable[ℱ t] (fun ω=>∫s in Ioc 0 t.1,(G s ω)^2) :=hG.integral_prod_left'
  have he : (fun ω=>∫s in Ioc 0 t.1,(G s ω)^2)=d.progressiveEnergy hT U t := by
    funext ω
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change (U (min (scalarTimeClamp d.T hT s) t) ω)^2=(U (scalarTimeClamp d.T hT s) ω)^2
    rw [min_eq_left]
    change max 0 (min d.T s)≤t.1
    exact max_le t.2.1 ((min_le_right _ _).trans hs.2)
  exact he ▸ hi

theorem progressiveEnergy_continuous_monotone
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (ω : Ω)
    (hpath : IntegrableOn (fun s=>(d.progressiveRealExtension hT U s ω)^2) (Ioc 0 d.T)) :
    Continuous (fun t=>d.progressiveEnergy hT U t ω) ∧
      Monotone (fun t=>d.progressiveEnergy hT U t ω) := by
  have hi : IntervalIntegrable (fun s=>(d.progressiveRealExtension hT U s ω)^2) volume 0 d.T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hpath
  have hc : ContinuousOn (fun t=>∫s in 0..t,(d.progressiveRealExtension hT U s ω)^2) (Icc 0 d.T) := by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hi (a:=0) left_mem_uIcc
  constructor
  · have hcr:=hc.comp_continuous continuous_subtype_val (fun t=>t.2)
    convert hcr using 1
    funext t
    exact (intervalIntegral.integral_of_le t.2.1).symm
  · intro s t hst
    change (∫r in Ioc 0 s.1,(d.progressiveRealExtension hT U r ω)^2)≤
      (∫r in Ioc 0 t.1,(d.progressiveRealExtension hT U r ω)^2)
    apply setIntegral_mono_set
      (hpath.mono_set (Ioc_subset_Ioc le_rfl t.2.2))
      (ae_of_all _ (fun _=>sq_nonneg _))
    exact ae_of_all _ (fun r hr=>⟨hr.1,hr.2.trans hst⟩)

end OriginalLSVCoefficientValues

/-- A continuous increasing energy version with all paths regular, obtained
by replacing a single measurable null set. The filtration augmentation is
constructed explicitly and no initial completeness is assumed. -/
theorem exists_regular_energy_version {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [OrderBot ι] [TopologicalSpace ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (A : ι→Ω→ℝ) (ha : StronglyAdapted ℱ A)
    (hp : ∀ᵐω∂μ,Continuous (A · ω) ∧ Monotone (A · ω) ∧ A ⊥ ω=0) :
    ∃B : ι→Ω→ℝ,StronglyAdapted (relativeCompletedFiltration μ ℱ) B ∧
      (∀ω,Continuous (B · ω) ∧ Monotone (B · ω) ∧ B ⊥ ω=0) ∧
      (∀ᵐω∂μ,∀t,B t ω=A t ω) := by
  classical
  obtain ⟨G,hGae,hGm,hGsub⟩:=Filter.IsMeasurablyGenerated.exists_measurable_subset hp
  let B:=fun t ω=>if ω∈G then A t ω else 0
  refine ⟨B,?_,?_,?_⟩
  · intro t
    have hG : MeasurableSet[relativeCompletedFiltration μ ℱ t] G := by
      refine ⟨hGm,univ,MeasurableSet.univ,?_⟩
      filter_upwards [hGae] with ω hω
      simp only [hω,mem_univ]
    exact ((ha t).mono (le_relativeCompletedFiltration μ ℱ t)).ite hG stronglyMeasurable_const
  · intro ω
    by_cases hω:ω∈G
    · simpa only [B,ite_eq_left hω] using (show Continuous (A · ω) ∧ Monotone (A · ω) ∧ A ⊥ ω=0 from hGsub hω)
    · simp only [B,ite_eq_right hω]
      exact ⟨continuous_const,monotone_const,trivial⟩
  · filter_upwards [hGae] with ω hω
    intro t
    exact ite_eq_left hω

end
end LSV
