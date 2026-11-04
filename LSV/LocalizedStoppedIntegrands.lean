import LSV.LocalizedProgressiveEnergyStops

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Cut an integrand after a finite stopping time. -/
def stoppedIntegrand {Ω ι : Type*} [LE ι]
    (U : ι→Ω→ℝ) (τ : Ω→ι) (t : ι) (ω : Ω) : ℝ := by
  classical
  exact if t≤τ ω then U t ω else 0

theorem stoppedIntegrand_progressive {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [PseudoMetrizableSpace ι]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (U : ι→Ω→ℝ) (hU : IsStronglyProgressive ℱ U) (τ : Ω→ι)
    (hτ : IsStoppingTime ℱ (fun ω=>((τ ω : ι):WithTop ι))) :
    IsStronglyProgressive ℱ (stoppedIntegrand U τ) := by
  classical
  have hmin : IsStronglyProgressive ℱ (fun t ω=>min t (τ ω)) := by
    simpa only [←WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using isStronglyProgressive_min_stopping_time hτ
  intro t
  letI : MeasurableSpace Ω:=ℱ t
  have hm : MeasurableSet {w : Iic t×Ω | (w.1:ι)=min (w.1:ι) (τ w.2)} :=
    measurableSet_eq_fun measurable_fst.subtype_val (hmin t).measurable
  have hi : StronglyMeasurable (fun w : Iic t×Ω=>if (w.1:ι)=min (w.1:ι) (τ w.2) then U w.1 w.2 else 0) :=
    (hU t).ite hm stronglyMeasurable_const
  convert hi using 1
  funext w
  simp only [stoppedIntegrand,eq_comm (a:=(w.1:ι)),min_eq_left_iff]
  by_cases h : (w.1:ι)≤τ w.2
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]

namespace OriginalLSVCoefficientValues

theorem stoppedIntegrand_energy_identity
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (τ : Ω→Icc (0:ℝ) d.T) (ω : Ω) :
    (∫s in Ioc 0 d.T,(d.progressiveRealExtension hT (stoppedIntegrand U τ) s ω)^2)=
      ∫s in Ioc 0 (τ ω).1,(d.progressiveRealExtension hT U s ω)^2 := by
  classical
  have he : (fun s=>(d.progressiveRealExtension hT (stoppedIntegrand U τ) s ω)^2)=ᵐ[volume.restrict (Ioc 0 d.T)]
      (Iic (τ ω).1).indicator (fun s=>(d.progressiveRealExtension hT U s ω)^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht : s∈Icc 0 d.T:=⟨hs.1.le,hs.2⟩
    have hc : (scalarTimeClamp d.T hT s).1=s:=scalarTimeClamp_value d.T hT s ht
    have hh : scalarTimeClamp d.T hT s≤τ ω ↔ s≤(τ ω).1:=by
      change (scalarTimeClamp d.T hT s).1≤(τ ω).1 ↔ _
      rw [hc]
    simp only [progressiveRealExtension,stoppedIntegrand,hh,Set.indicator_apply,Set.mem_Iic]
    split_ifs <;> simp
  rw [integral_congr_ae he,setIntegral_indicator measurableSet_Iic]
  have hset : Ioc 0 d.T∩Iic (τ ω).1=Ioc 0 (τ ω).1 := by
    ext s
    simp only [mem_inter_iff,mem_Ioc,mem_Iic]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans (τ ω).2.2⟩,h.2⟩⟩
  rw [hset]

/-- Pathwise stopped-energy bounds imply genuine L2(dt dμ) integrability.
The original, un-stopped energy need only be finite almost surely. -/
theorem stoppedIntegrand_memLp_of_energy_bound
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (τ : Ω→Icc (0:ℝ) d.T) (hτ : IsStoppingTime ℱ (fun ω=>((τ ω : Icc (0:ℝ) d.T):WithTop (Icc (0:ℝ) d.T))))
    (hpath : ∀ᵐω∂μ,IntegrableOn (fun s=>(d.progressiveRealExtension hT U s ω)^2) (Ioc 0 d.T))
    (R : ℝ) (hbound : ∀ᵐω∂μ,(∫s in Ioc 0 (τ ω).1,(d.progressiveRealExtension hT U s ω)^2)≤R) :
    MemLp (fun w : Ω×ℝ=>d.progressiveRealExtension hT (stoppedIntegrand U τ) w.2 w.1)
      2 (μ.prod (volume.restrict (Ioc 0 d.T))) := by
  letI : Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT⟩⟩
  let V:=d.progressiveRealExtension hT (stoppedIntegrand U τ)
  have hprog:=stoppedIntegrand_progressive ℱ U hU τ hτ
  have hm : Measurable (fun w : Ω×ℝ=>V w.2 w.1):=
    (d.progressiveRealExtension_measurable hT ℱ _ hprog).comp measurable_swap
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
  have hVpath : ∀ᵐω∂μ,Integrable (fun s=>(V s ω)^2) (volume.restrict (Ioc 0 d.T)) := by
    filter_upwards [hpath] with ω hω
    apply Integrable.mono' hω
      (((hm.pow_const 2).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact ae_of_all _ (fun s=>by
      change ‖(d.progressiveRealExtension hT (stoppedIntegrand U τ) s ω)^2‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simp only [progressiveRealExtension,stoppedIntegrand]
      split_ifs <;> nlinarith [sq_nonneg (U (scalarTimeClamp d.T hT s) ω)])
  refine ⟨hVpath,?_⟩
  have he : (fun ω=>∫s in Ioc 0 d.T,‖(V s ω)^2‖)=
      (fun ω=>∫s in Ioc 0 d.T,(V s ω)^2) := by
    funext ω
    apply integral_congr_ae
    exact ae_of_all _ (fun s=>Real.norm_of_nonneg (sq_nonneg _))
  rw [he]
  apply Integrable.mono' (integrable_const R)
    (hm.pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hbound] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun s=>sq_nonneg _))]
  exact (d.stoppedIntegrand_energy_identity hT U τ ω).trans_le hω

end OriginalLSVCoefficientValues
end
end LSV
