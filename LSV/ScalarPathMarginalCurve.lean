import LSV.ScalarPathBracketTime

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The actual time marginal of a continuous-path law, extended constantly
outside its horizon. No density of this law is assumed. -/
def scalarPathMarginal (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) (s : ℝ) : ProbabilityMeasure ℝ :=
  P.map (fun z => z (scalarTimeClamp T hT s))

theorem scalarPathMarginal_of_mem (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) (s : Icc (0:ℝ) T) :
    scalarPathMarginal T hT P s=P.map (fun z => z s) := by
  have he : scalarTimeClamp T hT s.1=s := Subtype.ext (scalarTimeClamp_value T hT s.1 s.2)
  simp only [scalarPathMarginal,he]

theorem scalarPathMarginal_integral (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) (s : ℝ)
    (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ x,f x ∂(scalarPathMarginal T hT P s:Measure ℝ))=
      ∫ z,f (z (scalarTimeClamp T hT s)) ∂(P:Measure C(Icc (0:ℝ) T,ℝ)) := by
  change (∫ x,f x ∂(P:Measure C(Icc (0:ℝ) T,ℝ)).map (fun z => z (scalarTimeClamp T hT s)))=_
  exact integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval _) hf

/-- Narrow continuity follows directly from continuity of each path and
bounded convergence. It does not rely on a transition density. -/
theorem scalarPathMarginal_continuous (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) :
    Continuous (scalarPathMarginal T hT P) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simp_rw [scalarPathMarginal_integral T hT P _ f f.continuous.stronglyMeasurable]
  apply continuous_of_dominated (bound:=fun _ => ‖f‖)
  · intro s
    exact (f.continuous.measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
  · intro s
    exact ae_of_all _ (fun z => f.norm_coe_le_norm _)
  · exact integrable_const _
  · exact ae_of_all _ (fun z => f.continuous.comp (z.continuous.comp (scalarTimeClamp T hT).continuous))

/-- Fubini for the occupation of this same path law. Both measurability and
integrability are derived from the bounded Borel test. -/
theorem scalarPathMarginal_time_pairing (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) (t : ℝ)
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) (C : ℝ) (hb : ∀ z,|F z|≤C) :
    (∫ z,(∫ s in Ioc 0 t,F (s,z (scalarTimeClamp T hT s))) ∂(P:Measure C(Icc (0:ℝ) T,ℝ)))=
      ∫ s in Ioc 0 t,∫ x,F (s,x) ∂(scalarPathMarginal T hT P s:Measure ℝ) := by
  let G := fun p : ℝ × C(Icc (0:ℝ) T,ℝ) => F (p.1,p.2 (scalarTimeClamp T hT p.1))
  have hm : Measurable G := hF.comp (measurable_fst.prodMk (by fun_prop))
  have hi : Integrable G ((volume.restrict (Ioc 0 t)).prod (P:Measure C(Icc (0:ℝ) T,ℝ))) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ (fun p => hb _))
  have he := integral_integral_swap (f:=fun s z => G (s,z)) hi
  change (∫ s in Ioc 0 t,∫ z,G (s,z) ∂(P:Measure C(Icc (0:ℝ) T,ℝ)))=
    (∫ z,(∫ s in Ioc 0 t,G (s,z)) ∂(P:Measure C(Icc (0:ℝ) T,ℝ))) at he
  rw [← he]
  apply integral_congr_ae
  exact ae_of_all _ (fun s => (scalarPathMarginal_integral T hT P s
    (fun x => F (s,x)) (hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).symm)

end
end LSV
