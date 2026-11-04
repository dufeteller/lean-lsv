import LSV.PlanarPathExit
import LSV.KilledProcessNonExplosion
import LSV.PlanarPathMarginalCurve

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The genuine marginal restricted to paths which have not left the open
ball by t. In particular the terminal time is not automatically surviving. -/
def planarKilledLaw (T : ℝ) (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (R : ℝ) (t : Icc (0:ℝ) T) : Measure (ℝ×ℝ) :=
  killedLaw (P:Measure _) (fun f=>f t) {f | PlanarPathAlive R t f}

theorem planarKilledLaw_integral (T : ℝ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) :
    (∫z,φ z ∂planarKilledLaw T P R t)=
      ∫f,{g | PlanarPathAlive R t g}.indicator (fun g=>φ (g t)) f ∂(P:Measure _) := by
  unfold planarKilledLaw killedLaw
  rw [integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval _) hφ.stronglyMeasurable,
    integral_indicator (planarPathAlive_measurableSet R t)]

theorem planarKilledLaw_mass (T : ℝ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T) :
    (planarKilledLaw T P R t).real univ=
      (P:Measure _).real {f | PlanarPathAlive R t f} :=
  killedLaw_mass _ _ (ContinuousMap.measurable_eval _) _

/-- The occupation of the same surviving paths, as an actual finite
measure on time and space. No density or disintegration is postulated. -/
def planarKilledOccupation (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T) :
    Measure (ℝ×(ℝ×ℝ)) :=
  (((volume.restrict (Ioc (0:ℝ) t.1)).prod (P:Measure _)).restrict
    {w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) | PlanarPathAlive R (scalarTimeClamp T hT w.1) w.2}).map
      (fun w=>(w.1,w.2 (scalarTimeClamp T hT w.1)))

instance planarKilledOccupation_isFiniteMeasure (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T) :
    IsFiniteMeasure (planarKilledOccupation T hT P R t) := by
  unfold planarKilledOccupation
  infer_instance

theorem planarKilledOccupation_time_mem (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T) :
    ∀ᵐw∂planarKilledOccupation T hT P R t,w.1∈Ioc (0:ℝ) t.1 := by
  unfold planarKilledOccupation
  apply (ae_map_iff (show Measurable
    (fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>(w.1,w.2 (scalarTimeClamp T hT w.1))) by fun_prop).aemeasurable
    (measurable_fst measurableSet_Ioc)).mpr
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc))

/-- Fubini identifies the occupation with integrals along precisely the
same surviving paths. A common almost-everywhere time bound suffices. -/
theorem planarKilledOccupation_path_pairing (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,|F (s,z)|≤B) :
    (∫w,F w ∂planarKilledOccupation T hT P R t)=
      ∫f,(∫s in Ioc (0:ℝ) t.1,
        {g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
          (fun g=>F (s,g (scalarTimeClamp T hT s))) f) ∂(P:Measure _) := by
  let E := {w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) | PlanarPathAlive R (scalarTimeClamp T hT w.1) w.2}
  have hE : MeasurableSet E:=planarPathAlive_clamp_measurableSet T hT R
  let G := fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>F (w.1,w.2 (scalarTimeClamp T hT w.1))
  have hm : Measurable G:=hF.comp (measurable_fst.prodMk (by fun_prop))
  have hi : Integrable G ((volume.restrict (Ioc (0:ℝ) t.1)).prod (P:Measure _)) :=
    (integrable_const B).mono' hm.aestronglyMeasurable (by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
      filter_upwards [hb.filter_mono (ae_restrict_le (s:=Ioc (0:ℝ) t.1))] with s hs
      exact ae_of_all _ (fun f=>hs _))
  unfold planarKilledOccupation
  rw [integral_map_of_stronglyMeasurable (show Measurable
      (fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>(w.1,w.2 (scalarTimeClamp T hT w.1))) by fun_prop)
      hF.stronglyMeasurable]
  change (∫w,G w ∂((volume.restrict (Ioc (0:ℝ) t.1)).prod (P:Measure _)).restrict E)=_
  rw [← integral_indicator hE,integral_prod_symm _ (hi.indicator hE)]
  rfl

/-- For each continuous path the surviving occupation is the integral
up to its capped exit. The possibly exceptional endpoint has zero time
measure, while the killed marginal keeps the exact survival event. -/
theorem planarKilledOccupation_path_primitive (T : ℝ) (hT : 0≤T)
    (R : ℝ) (t : Icc (0:ℝ) T) (F : ℝ×(ℝ×ℝ)→ℝ)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    (∫s in Ioc (0:ℝ) t.1,
      {g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
        (fun g=>F (s,g (scalarTimeClamp T hT s))) f)=
      planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f := by
  classical
  have he : ∀ᵐs∂volume.restrict (Ioc (0:ℝ) t.1),
      PlanarPathAlive R (scalarTimeClamp T hT s) f ↔ s≤(planarPathExit T hT R f).1 := by
    filter_upwards [(planarPathAlive_iff_lt_exit_ae T hT R f).filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right t.2.2) le_rfl)),
      ae_restrict_of_ae (volume.ae_ne (planarPathExit T hT R f).1)] with s hs hne
    exact hs.trans (lt_iff_le_and_ne.trans (and_iff_left hne))
  calc
    _ = ∫s in Ioc (0:ℝ) t.1,(Iic (planarPathExit T hT R f).1).indicator
        (fun s=>F (s,f (scalarTimeClamp T hT s))) s := by
      apply integral_congr_ae
      filter_upwards [he] with s hs
      simp only [indicator_apply,mem_setOf_eq,mem_Iic,hs]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic]
      rfl

theorem planarKilledOccupation_integral (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,|F (s,z)|≤B) :
    (∫w,F w ∂planarKilledOccupation T hT P R t)=
      ∫f,planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f ∂(P:Measure _) := by
  rw [planarKilledOccupation_path_pairing T hT P R t F hF B hb]
  exact integral_congr_ae (ae_of_all _ (planarKilledOccupation_path_primitive T hT R t F))

end
end LSV
