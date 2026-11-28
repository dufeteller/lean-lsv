import LSV.LocalizedPredictableAverages
import LSV.PlanarStoppedPastTests

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section

/-- An integrable (not necessarily bounded) past multiplier annihilates
a martingale increment whenever its products with the martingale are integrable. -/
theorem martingale_integrable_past_increment_integral_zero
    {Ω ι:Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω))
    (M:ι→Ω→ℝ) (hM:Martingale M ℱ μ) (s t:ι) (hst:s≤t)
    (H:Ω→ℝ) (hH:StronglyMeasurable[ℱ s] H)
    (hi:∀v:ι,Integrable (fun u=>H u*M v u) μ) :
    (∫u,H u*(M t u-M s u) ∂μ)=0 := by
  have he : (∫u,H u*M t u ∂μ)=∫u,H u*M s u ∂μ := by
    calc
      _ = ∫u,μ[(fun u=>H u*M t u)|ℱ s] u ∂μ := (integral_condExp (ℱ.le s)).symm
      _ = ∫u,H u*μ[M t|ℱ s] u ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hH (hi t) (hM.integrable t))
      _ = _ := integral_congr_ae ((hM.2 s t hst).mono
        (fun u hu=>congrArg (fun r:ℝ=>H u*r) hu))
  simp_rw [mul_sub]
  rw [integral_sub (hi t) (hi s),he,sub_self]

theorem martingale_integrable_past_setIncrement_zero
    {Ω ι:Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω))
    (M:ι→Ω→ℝ) (hM:Martingale M ℱ μ)
    (K:ℝ) (hb:∀ᵐu∂μ,∀v,‖M v u‖≤K)
    (s t:ι) (hst:s≤t) (E:Set Ω) (hE:MeasurableSet[ℱ s] E)
    (H:Ω→ℝ) (hH:StronglyMeasurable[ℱ s] H) (hiH:Integrable H μ) :
    (∫u in E,H u*(M t u-M s u) ∂μ)=0 := by
  have hEa := ℱ.le s E hE
  have hHi : Integrable (E.indicator H) μ := hiH.indicator hEa
  have he := martingale_integrable_past_increment_integral_zero μ ℱ M hM s t hst
    (E.indicator H) (hH.indicator hE) (fun v=>hHi.mul_bdd
      ((hM.stronglyAdapted v).mono (ℱ.le v)).aestronglyMeasurable (hb.mono (fun u hu=>hu v)))
  have hh (u:Ω) : E.indicator H u*(M t u-M s u)=E.indicator (fun u=>H u*(M t u-M s u)) u := by
    by_cases hu:u∈E <;> simp [hu]
  simp_rw [hh] at he
  rwa [integral_indicator hEa] at he

namespace OriginalLSVCoefficientValues

/-- The time primitive of a progressive field is adapted. No integrability
assumption is needed for this measurability statement. -/
theorem progressivePrimitive_adapted
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U) :
    StronglyAdapted ℱ (fun t u=>∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u) := by
  intro t
  let G:=fun s u=>U (min (scalarTimeClamp d.T hT s) t) u
  have hm : @Measurable (ℝ×Ω) (Iic t×Ω)
      ((inferInstance:MeasurableSpace ℝ).prod (ℱ t))
      ((inferInstance:MeasurableSpace (Iic t)).prod (ℱ t))
      (fun w=>(⟨min (scalarTimeClamp d.T hT w.1) t,by exact min_le_right (scalarTimeClamp d.T hT w.1) t⟩,w.2)) :=
    (((scalarTimeClamp d.T hT).measurable.comp measurable_fst).min measurable_const).subtype_mk.prodMk measurable_snd
  have hG : StronglyMeasurable[((inferInstance:MeasurableSpace ℝ).prod (ℱ t))]
      (fun w:ℝ×Ω=>G w.1 w.2) := (hU t).comp_measurable hm
  letI : MeasurableSpace Ω:=ℱ t
  have hi : StronglyMeasurable[ℱ t] (fun u=>∫s in Ioc 0 t.1,G s u) := hG.integral_prod_left'
  convert hi using 1
  funext u
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change U (scalarTimeClamp d.T hT s) u=U (min (scalarTimeClamp d.T hT s) t) u
  rw [min_eq_left]
  change max 0 (min d.T s)≤t.1
  exact max_le t.2.1 ((min_le_right _ _).trans hs.2)

/-- Multiplication by a uniformly bounded continuous martingale preserves
time-law L1 integrability of a progressive field. The bound is almost sure
and simultaneous in time, as supplied by localization. -/
theorem progressive_integrable_mul_bounded_martingale
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀u,Continuous (M · u)) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ)) :
    Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2*
      d.progressiveRealExtension hT M w.1 w.2) ((volume.restrict (Ioc 0 d.T)).prod μ) := by
  apply hi.mul_bdd (d.progressiveRealExtension_measurable hT ℱ M
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc)).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with w hw
  exact hw _

/-- The integration-by-parts correction for a time primitive and a
martingale. This definition uses only ordinary Lebesgue integrals. -/
def martingalePrimitiveProduct (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (M U:Icc (0:ℝ) d.T→Ω→ℝ) (t:Icc (0:ℝ) d.T) (u:Ω) : ℝ :=
  (∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u)*M t u-
    ∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u*d.progressiveRealExtension hT M s u

/-- Fubini for the actual product correction, including integration on
an arbitrary measurable event. Integrability follows from L1 drift and
the localized bound on the martingale. -/
theorem martingalePrimitiveProduct_integrable_setIntegral
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀u,Continuous (M · u)) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (t:Icc (0:ℝ) d.T) (E:Set Ω) (hE:MeasurableSet E) :
    Integrable (d.martingalePrimitiveProduct hT M U t) μ ∧
    (∫u in E,d.martingalePrimitiveProduct hT M U t u ∂μ)=
      ∫r in Ioc 0 t.1,∫u in E,d.progressiveRealExtension hT U r u*
        (M t u-d.progressiveRealExtension hT M r u) ∂μ := by
  let ν:=volume.restrict (Ioc (0:ℝ) t.1)
  let F:=fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2
  let W:=fun w:ℝ×Ω=>d.progressiveRealExtension hT M w.1 w.2
  have hle : ν≤volume.restrict (Ioc (0:ℝ) d.T) :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.2.2) le_rfl
  have hFi : Integrable F (ν.prod μ) := hi.mono_measure (Measure.prod_mono hle le_rfl)
  have hFWi : Integrable (fun w=>F w*W w) (ν.prod μ) :=
    (d.progressive_integrable_mul_bounded_martingale hT μ ℱ M hM hc K hb U hU hi).mono_measure
      (Measure.prod_mono hle le_rfl)
  have hFti : Integrable (fun w:ℝ×Ω=>F w*M t w.2) (ν.prod μ) :=
    hFi.mul_bdd (((hM.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable.comp_measurable measurable_snd)
      ((Measure.quasiMeasurePreserving_snd.ae hb).mono (fun w hw=>hw t))
  have hAi : Integrable (fun u=>(∫r,F (r,u) ∂ν)*M t u) μ :=
    hFi.integral_prod_right.mul_bdd ((hM.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (hb.mono (fun u hu=>hu t))
  have hNi : Integrable (d.martingalePrimitiveProduct hT M U t) μ := hAi.sub hFWi.integral_prod_right
  let G:=fun w:ℝ×Ω=>F w*(M t w.2-W w)
  have hGi : Integrable G (ν.prod μ) := by
    apply (hFti.sub hFWi).congr
    exact ae_of_all _ (fun w=>by dsimp [G]; ring)
  have he : d.martingalePrimitiveProduct hT M U t=ᵐ[μ](fun u=>∫r,G (r,u) ∂ν) := by
    filter_upwards [hFi.prod_left_ae,hFWi.prod_left_ae] with u hu hwu
    change (∫r,F (r,u) ∂ν)*M t u-(∫r,F (r,u)*W (r,u) ∂ν)=_
    rw [←integral_mul_const,←integral_sub (hu.mul_const (M t u)) hwu]
    apply integral_congr_ae
    exact ae_of_all _ (fun r=>by dsimp [G]; ring)
  refine ⟨hNi,?_⟩
  calc
    _ = ∫u in E,∫r,G (r,u) ∂ν ∂μ := integral_congr_ae (ae_restrict_of_ae he)
    _ = ∫r,∫u in E,G (r,u) ∂μ ∂ν :=
      (integral_prod_symm G (hGi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm.trans
        (integral_prod G (hGi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)))

/-- Integration by parts against an L1 progressive drift preserves the
martingale property when the driver is localized bounded. The proof uses
conditional expectation and Fubini, without assuming an Itô integral or a
quadratic compensator for the driver. -/
theorem martingalePrimitiveProduct_martingale
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀u,Continuous (M · u)) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ)) :
    Martingale (d.martingalePrimitiveProduct hT M U) ℱ μ := by
  let ν:=volume.restrict (Ioc (0:ℝ) d.T)
  let F:=fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2
  let W:=fun w:ℝ×Ω=>d.progressiveRealExtension hT M w.1 w.2
  have hMp := hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have hA := d.progressivePrimitive_adapted hT ℱ U hU
  have hB := d.progressivePrimitive_adapted hT ℱ (fun t u=>U t u*M t u) (hU.mul hMp)
  have hNa : StronglyAdapted ℱ (d.martingalePrimitiveProduct hT M U) :=
    fun t=>((hA t).mul (hM.stronglyAdapted t)).sub (hB t)
  have hNi (t:Icc (0:ℝ) d.T) :=
    (d.martingalePrimitiveProduct_integrable_setIntegral hT μ ℱ M hM hc K hb U hU hi t univ MeasurableSet.univ).1
  have hWm : Measurable W := d.progressiveRealExtension_measurable hT ℱ M hMp
  have hG (v:Icc (0:ℝ) d.T) : Integrable (fun w:ℝ×Ω=>F w*(M v w.2-W w)) (ν.prod μ) := by
    apply hi.mul_bdd
      ((((hM.stronglyAdapted v).mono (ℱ.le v)).measurable.comp measurable_snd).sub hWm).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with w hw
    exact (norm_sub_le _ _).trans (add_le_add (hw v) (hw _))
  refine ⟨hNa,?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hNi t)
    (fun _ _ _=>(hNi s).integrableOn) _ (hNa s).aestronglyMeasurable
  intro E hE _
  let f:=fun (v:Icc (0:ℝ) d.T) r=>∫u in E,F (r,u)*(M v u-W (r,u)) ∂μ
  have hfi (v:Icc (0:ℝ) d.T) : Integrable (f v) ν := by
    exact ((hG v).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  have hpast : (∫r in Ioc 0 s.1,f t r)=(∫r in Ioc 0 s.1,f s r) := by
    apply integral_congr_ae
    have hle : volume.restrict (Ioc (0:ℝ) s.1)≤ν :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl s.2.2) (le_refl volume)
    filter_upwards [hi.prod_right_ae.filter_mono (ae_mono hle),ae_restrict_mem measurableSet_Ioc] with r hir hr
    let v:=scalarTimeClamp d.T hT r
    have hv : v.1=r := scalarTimeClamp_value d.T hT r ⟨hr.1.le,hr.2.trans s.2.2⟩
    have hvs : v≤s := by change v.1≤s.1; rw [hv]; exact hr.2
    have hvmeas := (hU.stronglyAdapted v).mono (ℱ.mono hvs)
    have hz := martingale_integrable_past_setIncrement_zero μ ℱ M hM K hb s t hst E hE
      (U v) hvmeas hir
    have hgv (a:Icc (0:ℝ) d.T) : Integrable (fun u=>U v u*(M a u-M v u)) μ :=
      hir.mul_bdd (((hM.stronglyAdapted a).mono (ℱ.le a)).sub
        ((hM.stronglyAdapted v).mono (ℱ.le v))).aestronglyMeasurable
        (hb.mono (fun u hu=>(norm_sub_le _ _).trans (add_le_add (hu a) (hu v))))
    have heq : f t r-f s r=(∫u in E,U v u*(M t u-M s u) ∂μ) := by
      dsimp only [f,F,W,progressiveRealExtension]
      rw [←integral_sub (hgv t).integrableOn (hgv s).integrableOn]
      apply integral_congr_ae
      exact ae_of_all _ (fun u=>by dsimp [v]; ring)
    exact sub_eq_zero.mp (heq.trans hz)
  have hfuture : (∫r in Ioc s.1 t.1,f t r)=0 := by
    apply integral_eq_zero_of_ae
    have hle : volume.restrict (Ioc s.1 t.1)≤ν :=
      Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) (le_refl volume)
    filter_upwards [hi.prod_right_ae.filter_mono (ae_mono hle),ae_restrict_mem measurableSet_Ioc] with r hir hr
    let v:=scalarTimeClamp d.T hT r
    have hv : v.1=r := scalarTimeClamp_value d.T hT r ⟨s.2.1.trans hr.1.le,hr.2.trans t.2.2⟩
    have hsv : s≤v := by change s.1≤v.1; rw [hv]; exact hr.1.le
    have hvt : v≤t := by change v.1≤t.1; rw [hv]; exact hr.2
    exact martingale_integrable_past_setIncrement_zero μ ℱ M hM K hb v t hvt E
      (ℱ.mono hsv E hE) (U v) (hU.stronglyAdapted v) hir
  have hsplit : (∫r in Ioc 0 t.1,f t r)=(∫r in Ioc 0 s.1,f t r)+(∫r in Ioc s.1 t.1,f t r) := by
    rw [←setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((show IntegrableOn (f t) (Ioc (0:ℝ) d.T) volume from hfi t).mono_set (Ioc_subset_Ioc le_rfl s.2.2))
      ((show IntegrableOn (f t) (Ioc (0:ℝ) d.T) volume from hfi t).mono_set (Ioc_subset_Ioc s.2.1 t.2.2)),Ioc_union_Ioc_eq_Ioc s.2.1 hst]
  rw [(d.martingalePrimitiveProduct_integrable_setIntegral hT μ ℱ M hM hc K hb U hU hi t E (ℱ.le s E hE)).2,
    (d.martingalePrimitiveProduct_integrable_setIntegral hT μ ℱ M hM hc K hb U hU hi s E (ℱ.le s E hE)).2]
  exact (hsplit.trans (by rw [hfuture,add_zero,hpast])).symm


end OriginalLSVCoefficientValues
end
end LSV
