import LSV.PlanarPathOccupationL1
import LSV.PlanarContinuousPastMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- A Borel coefficient has Borel time primitives on path space. No
spatial regularity or bound on the coefficient is required. -/
theorem planarPathCoefficientIntegral_measurable
    (T : ℝ) (hT : 0≤T) (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (t : ℝ) :
    Measurable (planarPathCoefficientIntegral F T hT t) := by
  have hm : Measurable (fun w:ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>
      F (w.1,w.2 (scalarTimeClamp T hT w.1))) :=
    hF.comp (measurable_fst.prodMk (by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_left'
    (μ:=volume.restrict (Ioc (0:ℝ) t))).measurable

/-- The expectation of an absolute time primitive is bounded by the L1
budget on the same occupation. This works at every time in the horizon. -/
theorem planarPathOccupation_primitive_L1_bound (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F)
    (hi : Integrable F ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))
    (t : Icc (0:ℝ) T) :
    Integrable (planarPathCoefficientIntegral F T hT t) (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) ∧
      (∫u,|planarPathCoefficientIntegral F T hT t u| ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
        ∫w,|F w| ∂((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
          (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)) := by
  let ev := fun w:ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)=>(w.1,w.2 (scalarTimeClamp T hT w.1))
  have hev : Measurable ev := by dsimp [ev]; fun_prop
  have hg : Integrable (F ∘ ev) ((compactTimeMeasure T).prod (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))) := by
    rw [planarPathOccupation_eq_map T hT P] at hi
    exact (integrable_map_measure hF.aestronglyMeasurable hev.aemeasurable).mp hi
  have hle : volume.restrict (Ioc (0:ℝ) t.1)≤compactTimeMeasure T :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) le_rfl
  have hgp := hg.mono_measure (Measure.prod_mono hle (le_refl (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))))
  refine ⟨hgp.integral_prod_right,?_⟩
  calc
    _ ≤ ∫u,(∫s in Ioc (0:ℝ) t.1,|F (s,u (scalarTimeClamp T hT s))|)
        ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
      apply integral_mono hgp.integral_prod_right.abs hgp.abs.integral_prod_right
      intro u
      exact abs_integral_le_integral_abs
    _ = ∫w,|(F ∘ ev) w| ∂(volume.restrict (Ioc (0:ℝ) t.1)).prod
        (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := (integral_prod_symm _ hgp.abs).symm
    _ ≤ ∫w,|(F ∘ ev) w| ∂(compactTimeMeasure T).prod
        (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) :=
      integral_mono_measure (Measure.prod_mono hle le_rfl) (ae_of_all _ (fun _=>abs_nonneg _)) hg.abs
    _ = _ := by
      rw [planarPathOccupation_eq_map T hT P]
      exact (integral_map_of_stronglyMeasurable hev
        (continuous_abs.measurable.comp hF).stronglyMeasurable).symm

/-- Occupation integrability gives one event on which subtraction of
primitives is legitimate simultaneously at all times. -/
theorem planarPathOccupation_primitive_sub_ae (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (F G : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable F ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))
    (hiG : Integrable G ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P))) :
    ∀ᵐu∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)),∀t:Icc (0:ℝ) T,
      planarPathCoefficientIntegral F T hT t u-planarPathCoefficientIntegral G T hT t u=
        planarPathCoefficientIntegral (fun w=>F w-G w) T hT t u := by
  filter_upwards [(planarPathOccupation_integrable_pairing T hT P F hF hiF).1,
    (planarPathOccupation_integrable_pairing T hT P G hG hiG).1] with u hf hg
  intro t
  exact (integral_sub
    (hf.mono_measure (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) le_rfl))
    (hg.mono_measure (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) le_rfl))).symm

/-- Bounded path observations multiply the original occupation L1 error
by at most their sup norm. In particular the observation may depend on
the entire past; no independence is used. -/
theorem planarPathOccupation_observation_error (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (F G : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable F ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))
    (hiG : Integrable G ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))
    (B : C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (t:Icc (0:ℝ) T) :
    |∫u,B u*(planarPathCoefficientIntegral F T hT t u-planarPathCoefficientIntegral G T hT t u)
      ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))|≤
      ‖B‖*(∫w,|F w-G w| ∂((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P))) := by
  have hD := planarPathOccupation_primitive_L1_bound T hT P (fun w=>F w-G w)
    (hF.sub hG) (hiF.sub hiG) t
  rw [integral_congr_ae ((planarPathOccupation_primitive_sub_ae T hT P F G hF hG hiF hiG).mono
    (fun u hu=>by rw [hu t]))]
  calc
    _ ≤ ∫u,|B u*planarPathCoefficientIntegral (fun w=>F w-G w) T hT t u|
        ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := abs_integral_le_integral_abs
    _ ≤ ∫u,‖B‖*|planarPathCoefficientIntegral (fun w=>F w-G w) T hT t u|
        ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
      apply integral_mono (hD.1.bdd_mul B.continuous.measurable.aestronglyMeasurable
        (ae_of_all _ (fun u=>B.norm_coe_le_norm u))).abs (hD.1.abs.const_mul ‖B‖)
      intro u
      change |B u*planarPathCoefficientIntegral (fun w=>F w-G w) T hT t u|≤
        ‖B‖*|planarPathCoefficientIntegral (fun w=>F w-G w) T hT t u|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (B.norm_coe_le_norm u) (abs_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hD.2 (norm_nonneg _)

end
end LSV
