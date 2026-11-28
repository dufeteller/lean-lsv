import LSV.PlanarPathMarginalCurve
import LSV.NarrowContinuousKernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- The occupation of a continuous-path law is the pushforward of time
times that very same path law by evaluation. -/
theorem planarPathOccupation_eq_map (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) :
    (compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT P)
      (planarPathMarginal_continuous T hT P)=
        ((compactTimeMeasure T).prod (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))).map
          (fun w:ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>(w.1,w.2 (scalarTimeClamp T hT w.1))) := by
  have hev : Measurable (fun w:ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>
      (w.1,w.2 (scalarTimeClamp T hT w.1))) := by fun_prop
  ext s hs
  rw [Measure.compProd_apply hs,Measure.map_apply hev hs,Measure.prod_apply (hs.preimage hev)]
  congr 1
  funext t
  change ((P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).map (fun u=>u (scalarTimeClamp T hT t))) (Prod.mk t ⁻¹' s)=_
  rw [Measure.map_apply (ContinuousMap.measurable_eval _) (measurable_prodMk_left hs)]
  rfl

/-- Fubini for integrable Borel coefficients on the actual occupation.
Neither a uniform coefficient bound nor a moment of the initial state
is needed. All pathwise and expected integrals refer to the same law. -/
theorem planarPathOccupation_integrable_pairing (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F)
    (hi : Integrable F ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P))) :
    (∀ᵐu∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)),Integrable (fun s=>F (s,u (scalarTimeClamp T hT s))) (compactTimeMeasure T)) ∧
    Integrable (fun u=>∫s,F (s,u (scalarTimeClamp T hT s)) ∂compactTimeMeasure T)
      (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) ∧
    (∫w,F w ∂((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))=
        ∫u,(∫s,F (s,u (scalarTimeClamp T hT s)) ∂compactTimeMeasure T)
          ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
  let ev := fun w:ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>(w.1,w.2 (scalarTimeClamp T hT w.1))
  have hev : Measurable ev := by dsimp [ev]; fun_prop
  have hg : Integrable (F ∘ ev) ((compactTimeMeasure T).prod (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))) := by
    rw [planarPathOccupation_eq_map T hT P] at hi
    exact (integrable_map_measure hF.aestronglyMeasurable hev.aemeasurable).mp hi
  refine ⟨hg.prod_left_ae,hg.integral_prod_right,?_⟩
  rw [planarPathOccupation_eq_map T hT P,
    integral_map_of_stronglyMeasurable hev hF.stronglyMeasurable]
  exact integral_prod_symm (F ∘ ev) hg

/-- Integrability on the occupation gives an almost surely continuous
time primitive, including at both endpoints, for an unbounded Borel
coefficient. -/
theorem planarPathOccupation_continuous_primitive (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F)
    (hi : Integrable F ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P))) :
    ∀ᵐu∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)),
      Continuous (fun t:Icc (0:ℝ) T=>planarPathCoefficientIntegral F T hT t u) := by
  filter_upwards [(planarPathOccupation_integrable_pairing T hT P F hF hi).1] with u hu
  have hI : IntegrableOn (fun s=>F (s,u (scalarTimeClamp T hT s))) (Ioc 0 T) :=
    hu.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hh : IntervalIntegrable (fun s=>F (s,u (scalarTimeClamp T hT s))) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hI
  have hc : ContinuousOn (fun t=>∫s in 0..t,F (s,u (scalarTimeClamp T hT s))) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hh (a:=0) left_mem_uIcc
  have hcr := hc.comp_continuous continuous_subtype_val (fun t=>t.2)
  convert hcr using 1
  funext t
  exact (intervalIntegral.integral_of_le t.2.1).symm

end
end LSV
