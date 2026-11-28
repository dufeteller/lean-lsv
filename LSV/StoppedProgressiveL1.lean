import LSV.LocalizedStoppedIntegrands

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Stopping the integrand gives the primitive up to the actual stopping
time, and never integrates a frozen post-stop path. This is pathwise and
does not require integrability assumptions. -/
theorem stoppedIntegrand_primitive_prefix
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T) {Ω:Type*}
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (τ:Ω→Icc (0:ℝ) d.T)
    (t:Icc (0:ℝ) d.T) (u:Ω) :
    (∫s in Ioc 0 t.1,d.progressiveRealExtension hT (stoppedIntegrand U τ) s u)=
      ∫s in Ioc 0 (min t (τ u)).1,d.progressiveRealExtension hT U s u := by
  classical
  have he : (fun s=>d.progressiveRealExtension hT (stoppedIntegrand U τ) s u)=ᵐ[volume.restrict (Ioc 0 t.1)]
      (Iic (τ u).1).indicator (fun s=>d.progressiveRealExtension hT U s u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hv : (scalarTimeClamp d.T hT s).1=s := scalarTimeClamp_value d.T hT s ⟨hs.1.le,hs.2.trans t.2.2⟩
    have hh : scalarTimeClamp d.T hT s≤τ u ↔ s≤(τ u).1 := by
      change (scalarTimeClamp d.T hT s).1≤(τ u).1 ↔ _
      rw [hv]
    simp only [progressiveRealExtension,stoppedIntegrand,hh,indicator_apply,mem_Iic]
  rw [integral_congr_ae he,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic]
  have hmin:((min t (τ u):Icc (0:ℝ) d.T):ℝ)=min t.1 (τ u).1 := by
    rcases le_total t (τ u) with h|h
    · rw [min_eq_left h,min_eq_left (show t.1≤(τ u).1 from h)]
    · rw [min_eq_right h,min_eq_right (show (τ u).1≤t.1 from h)]
  rw [hmin]

/-- Stopping an L1 progressive coefficient keeps its actual time-law
integrability. No square moment or bound on its total variation is needed. -/
theorem stoppedIntegrand_integrable_timeLaw
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (τ:Ω→Icc (0:ℝ) d.T)
    (hτ:IsStoppingTime ℱ (fun u=>(τ u:WithTop (Icc (0:ℝ) d.T)))) :
    Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT (stoppedIntegrand U τ) w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ) := by
  letI : Nonempty (Icc (0:ℝ) d.T) := ⟨⟨0,le_rfl,hT⟩⟩
  have hp:=stoppedIntegrand_progressive ℱ U hU τ hτ
  apply hi.norm.mono' (d.progressiveRealExtension_measurable hT ℱ _ hp).aestronglyMeasurable
  apply ae_of_all
  intro w
  dsimp only [progressiveRealExtension,stoppedIntegrand]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (U (scalarTimeClamp d.T hT w.1) w.2)

end OriginalLSVCoefficientValues
end
end LSV
