import LSV.PlanarKilledOccupation
import LSV.NarrowContinuousKernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem planarKilledLaw_lintegral (T : ℝ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (φ : ℝ×ℝ→ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻z,φ z ∂planarKilledLaw T P R t)=
      ∫⁻f,{g | PlanarPathAlive R t g}.indicator (fun g=>φ (g t)) f ∂(P:Measure _) := by
  unfold planarKilledLaw killedLaw
  rw [lintegral_map hφ (ContinuousMap.measurable_eval _),
    lintegral_indicator (planarPathAlive_measurableSet R t)]

/-- Tonelli disintegrates the actual surviving occupation into the actual
surviving marginals of the same path law. The test may be unbounded. -/
theorem planarKilledOccupation_lintegral (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (F : ℝ×(ℝ×ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻w,F w ∂planarKilledOccupation T hT P R t)=
      ∫⁻s in Ioc (0:ℝ) t.1,∫⁻z,F (s,z)
        ∂planarKilledLaw T P R (scalarTimeClamp T hT s) := by
  let E := {w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) |
    PlanarPathAlive R (scalarTimeClamp T hT w.1) w.2}
  have hE : MeasurableSet E := planarPathAlive_clamp_measurableSet T hT R
  let G := fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>
    F (w.1,w.2 (scalarTimeClamp T hT w.1))
  have hm : Measurable G := hF.comp (measurable_fst.prodMk (by fun_prop))
  unfold planarKilledOccupation
  rw [lintegral_map hF (show Measurable
    (fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>(w.1,w.2 (scalarTimeClamp T hT w.1))) by fun_prop)]
  change (∫⁻w,G w ∂((volume.restrict (Ioc (0:ℝ) t.1)).prod (P:Measure _)).restrict E)=_
  rw [← lintegral_indicator hE,lintegral_prod _ (hm.indicator hE).aemeasurable]
  apply lintegral_congr
  intro s
  rw [planarKilledLaw_lintegral T P R (scalarTimeClamp T hT s)
    (fun z=>F (s,z)) (hF.comp (measurable_const.prodMk measurable_id))]
  rfl

/-- Pointwise domination of the surviving laws implies domination for
every nonnegative space-time test. It is derived by Tonelli, not supplied
as an occupation estimate. -/
theorem planarKilledOccupation_lintegral_le_curve (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (hd : ∀s:Icc (0:ℝ) T,planarKilledLaw T P R s≤(q s.1:Measure (ℝ×ℝ)))
    (F : ℝ×(ℝ×ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻w,F w ∂planarKilledOccupation T hT P R t)≤
      ∫⁻w,F w ∂((volume.restrict (Ioc (0:ℝ) t.1)) ⊗ₘ narrowContinuousKernel q hq) := by
  rw [planarKilledOccupation_lintegral T hT P R t F hF,
    Measure.lintegral_compProd hF]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hc : (scalarTimeClamp T hT s).1=s := by
    simp only [scalarTimeClamp,ContinuousMap.coe_mk,
      min_eq_right (hs.2.trans t.2.2),max_eq_right hs.1.le]
  have hh := hd (scalarTimeClamp T hT s)
  rw [hc] at hh
  exact lintegral_mono' hh le_rfl

/-- The killed occupation is dominated by the reference curve occupation
as a measure, from domination of the genuine killed marginal at each time.
Both measures use the same time interval and no initial moment is required. -/
theorem planarKilledOccupation_le_curve (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (hd : ∀s:Icc (0:ℝ) T,planarKilledLaw T P R s≤(q s.1:Measure (ℝ×ℝ))) :
    planarKilledOccupation T hT P R t≤
      (volume.restrict (Ioc (0:ℝ) t.1)) ⊗ₘ narrowContinuousKernel q hq := by
  apply Measure.le_iff.mpr
  intro A hA
  have hh := planarKilledOccupation_lintegral_le_curve T hT P R t q hq hd
    (A.indicator (fun _=> (1:ℝ≥0∞))) (measurable_const.indicator hA)
  simpa only [lintegral_indicator hA,lintegral_const,one_mul,
    Measure.restrict_apply_univ] using hh

end
end LSV
