import LSV.PlanarNaturalPathFiltration
import LSV.ContinuousPastMeasureSeparation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Continuous past tests imply the full martingale property for the natural
coordinate filtration. No conditional expectation identity is assumed. -/
theorem planarPath_martingale_of_continuous_past_tests (T : ℝ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (M : Icc (0:ℝ) T → C(Icc (0:ℝ) T,ℝ×ℝ) → ℝ)
    (hm : ∀ t,Continuous (M t)) (hpast : ∀ t : Icc (0:ℝ) T,PlanarPathPast t (M t))
    (hi : ∀ t,Integrable (M t) (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))
    (htest : ∀ s t : Icc (0:ℝ) T,s≤t→∀ F : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ,PlanarPathPast s F→
      (∫ z,F z*(M t z-M s z) ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0) :
    Martingale M (planarNaturalPathFiltration T) (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
  have had : StronglyAdapted (planarNaturalPathFiltration T) M :=
    fun t=>planarPathPast_stronglyMeasurable t (M t) (hm t) (hpast t)
  refine ⟨had,?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (planarNaturalPathFiltration T |>.le s) (hi t)
    (fun A _ _=>(hi s).integrableOn) _ (had s).aestronglyMeasurable
  intro A hA _
  rw [planarNaturalPathFiltration_eq_comap] at hA
  obtain ⟨B,hB,rfl⟩ := hA
  have hz := setIntegral_preimage_zero_of_continuous_tests (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))
    (fun z=>M t z-M s z) ((hm t).sub (hm s)).measurable ((hi t).sub (hi s))
    (planarStoppedPath s) (planarStoppedPath_continuous s).measurable (fun f=>?_) B hB
  · rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at hz
    exact (sub_eq_zero.mp hz).symm
  · exact htest s t hst (f.compContinuous ⟨planarStoppedPath s,planarStoppedPath_continuous s⟩)
      (planarStoppedPath_past s f)

end
end LSV
