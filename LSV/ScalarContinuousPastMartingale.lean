import LSV.ScalarNaturalPathFiltration
import LSV.ContinuousPastMeasureSeparation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Continuous past tests imply the full martingale property for the natural
coordinate filtration. No conditional expectation identity is assumed. -/
theorem scalarPath_martingale_of_continuous_past_tests (T : ℝ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ))
    (M : Icc (0:ℝ) T → C(Icc (0:ℝ) T,ℝ) → ℝ)
    (hm : ∀ t,Continuous (M t)) (hpast : ∀ t : Icc (0:ℝ) T,ScalarPathPast t (M t))
    (hi : ∀ t,Integrable (M t) (P:Measure C(Icc (0:ℝ) T,ℝ)))
    (htest : ∀ s t : Icc (0:ℝ) T,s≤t→∀ F : C(Icc (0:ℝ) T,ℝ) →ᵇ ℝ,ScalarPathPast s F→
      (∫ z,F z*(M t z-M s z) ∂(P:Measure C(Icc (0:ℝ) T,ℝ)))=0) :
    Martingale M (scalarNaturalPathFiltration T) (P:Measure C(Icc (0:ℝ) T,ℝ)) := by
  have had : StronglyAdapted (scalarNaturalPathFiltration T) M :=
    fun t=>scalarPathPast_stronglyMeasurable t (M t) (hm t) (hpast t)
  refine ⟨had,?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (scalarNaturalPathFiltration T |>.le s) (hi t)
    (fun A _ _=>(hi s).integrableOn) _ (had s).aestronglyMeasurable
  intro A hA _
  rw [scalarNaturalPathFiltration_eq_comap] at hA
  obtain ⟨B,hB,rfl⟩ := hA
  have hz := setIntegral_preimage_zero_of_continuous_tests (P:Measure C(Icc (0:ℝ) T,ℝ))
    (fun z=>M t z-M s z) ((hm t).sub (hm s)).measurable ((hi t).sub (hi s))
    (scalarStoppedPath s) (scalarStoppedPath_continuous s).measurable (fun f=>?_) B hB
  · rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at hz
    exact (sub_eq_zero.mp hz).symm
  · exact htest s t hst (f.compContinuous ⟨scalarStoppedPath s,scalarStoppedPath_continuous s⟩)
      (scalarStoppedPath_past s f)

end
end LSV
