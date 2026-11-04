import LSV.PlanarPathGeneratorProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The actual time marginal of a continuous-path law, extended constantly
outside its horizon. No density of this law is assumed. -/
def planarPathMarginal (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (s : ℝ) : ProbabilityMeasure (ℝ×ℝ) :=
  P.map (fun z => z (scalarTimeClamp T hT s))

theorem planarPathMarginal_of_mem (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (s : Icc (0:ℝ) T) :
    planarPathMarginal T hT P s=P.map (fun z => z s) := by
  have he : scalarTimeClamp T hT s.1=s := Subtype.ext (scalarTimeClamp_value T hT s.1 s.2)
  simp only [planarPathMarginal,he]

theorem planarPathMarginal_integral (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (s : ℝ)
    (f : ℝ×ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ x,f x ∂(planarPathMarginal T hT P s:Measure (ℝ×ℝ)))=
      ∫ z,f (z (scalarTimeClamp T hT s)) ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
  change (∫ x,f x ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).map (fun z => z (scalarTimeClamp T hT s)))=_
  exact integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval _) hf

/-- Narrow continuity follows directly from continuity of each path and
bounded convergence. It does not rely on a transition density. -/
theorem planarPathMarginal_continuous (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Continuous (planarPathMarginal T hT P) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simp_rw [planarPathMarginal_integral T hT P _ f f.continuous.stronglyMeasurable]
  apply continuous_of_dominated (bound:=fun _ => ‖f‖)
  · intro s
    exact (f.continuous.measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
  · intro s
    exact ae_of_all _ (fun z => f.norm_coe_le_norm _)
  · exact integrable_const _
  · exact ae_of_all _ (fun z => f.continuous.comp (z.continuous.comp (scalarTimeClamp T hT).continuous))

/-- Fubini for the occupation of this same path law. Both measurability and
integrability are derived from the Borel test and one common full-measure
time set on which it is bounded uniformly in the state. -/
theorem planarPathMarginal_time_pairing (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (t : ℝ)
    (F : ℝ × (ℝ×ℝ) → ℝ) (hF : Measurable F) (C : ℝ) (hb : ∀ᵐs∂volume,∀z,|F (s,z)|≤C) :
    (∫ z,(∫ s in Ioc 0 t,F (s,z (scalarTimeClamp T hT s))) ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=
      ∫ s in Ioc 0 t,∫ x,F (s,x) ∂(planarPathMarginal T hT P s:Measure (ℝ×ℝ)) := by
  let G := fun p : ℝ × C(Icc (0:ℝ) T,ℝ×ℝ) => F (p.1,p.2 (scalarTimeClamp T hT p.1))
  have hm : Measurable G := hF.comp (measurable_fst.prodMk (by fun_prop))
  have hi : Integrable G ((volume.restrict (Ioc 0 t)).prod (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
      filter_upwards [hb.filter_mono (ae_restrict_le (s:=Ioc 0 t))] with s hs
      exact ae_of_all _ (fun f=>hs _))
  have he := integral_integral_swap (f:=fun s z => G (s,z)) hi
  change (∫ s in Ioc 0 t,∫ z,G (s,z) ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=
    (∫ z,(∫ s in Ioc 0 t,G (s,z)) ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))) at he
  rw [← he]
  apply integral_congr_ae
  exact ae_of_all _ (fun s => (planarPathMarginal_integral T hT P s
    (fun x => F (s,x)) (hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).symm)

end
end LSV
