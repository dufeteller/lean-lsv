import LSV.ScalarSolutionMapExistence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Once a measurable path map is known on one input law, applying it to
any other input with that law gives the same joint input/solution law. -/
theorem measurable_factor_joint_law_transfer {Ω Ω' E Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Ω') (I : Ω → E) (hI : Measurable I)
    (J : Ω' → E) (hJ : HasLaw J (μ.map I) ν)
    (X : Ω → Y) (hX : Measurable X) (F : E → Y) (hF : Measurable F)
    (he : X=ᵐ[μ](F ∘ I)) :
    HasLaw (fun ω => (J ω,F (J ω))) (μ.map (fun ω => (I ω,X ω))) ν := by
  let G := fun u => (u,F u)
  have hG : Measurable G := measurable_id.prodMk hF
  have hsource : HasLaw (fun ω => G (I ω)) (μ.map (fun ω => (I ω,X ω))) μ := by
    apply (hasLaw_map (hI.prodMk hX).aemeasurable).congr
    filter_upwards [he] with ω hω
    change (I ω,F (I ω))=(I ω,X ω)
    rw [hω]
    rfl
  exact HasLaw.comp_of_hasLaw_comp hG.aemeasurable (hasLaw_map hI.aemeasurable) hJ hsource

/-- The path law itself transfers. This lemma does not assert that an
Itô integral transfers without checking its predictable approximants. -/
theorem measurable_factor_law_transfer {Ω Ω' E Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Ω') (I : Ω → E) (hI : Measurable I)
    (J : Ω' → E) (hJ : HasLaw J (μ.map I) ν)
    (X : Ω → Y) (hX : Measurable X) (F : E → Y) (hF : Measurable F)
    (he : X=ᵐ[μ](F ∘ I)) : HasLaw (F ∘ J) (μ.map X) ν := by
  have hsource : HasLaw (fun ω => F (I ω)) (μ.map X) μ :=
    (hasLaw_map hX.aemeasurable).congr he.symm
  change HasLaw (fun ω => F (J ω)) (μ.map X) ν
  exact HasLaw.comp_of_hasLaw_comp (f:=F) hF.aemeasurable (hasLaw_map hI.aemeasurable) hJ hsource

/-- If the source path is recovered from its input, the input itself is
recovered after transferring that path map. This keeps the driving noise
and initial state coupled to the very same transported solution. -/
theorem measurable_factor_input_recovery {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableEq E]
    (μ : Measure Ω) (ν : Measure Ω') (I : Ω → E) (hI : Measurable I)
    (J : Ω' → E) (hJ : HasLaw J (μ.map I) ν)
    (F : E → Ω) (hF : Measurable F)
    (he : ∀ᵐ ω ∂μ,F (I ω)=ω) :
    ∀ᵐ ω ∂ν,I (F (J ω))=J ω := by
  have hs : MeasurableSet {u : E | I (F u)=u} :=
    measurableSet_eq_fun (hI.comp hF) measurable_id
  have hin : ∀ᵐ u ∂μ.map I,I (F u)=u :=
    (ae_map_iff hI.aemeasurable hs).mpr (by
      filter_upwards [he] with ω hω
      rw [hω])
  rw [← hJ.map_eq] at hin
  exact ae_of_ae_map hJ.aemeasurable hin

/-- Past-only coordinate versions transfer under equality of input laws.
The result is adaptation up to null sets, without assuming completeness
of a given ambient probability space. -/
theorem continuous_solution_past_factor_transfer {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    (T : ℝ) (I : Ω → ℝ × C(Icc (0:ℝ) T,ℝ)) (hI : Measurable I)
    (J : Ω' → ℝ × C(Icc (0:ℝ) T,ℝ)) (hJ : HasLaw J (μ.map I) ν)
    (F : ℝ × C(Icc (0:ℝ) T,ℝ) → C(Icc (0:ℝ) T,ℝ)) (hF : Measurable F)
    (t : Icc (0:ℝ) T) (f : ℝ × C(Icc (0:ℝ) T,ℝ) → ℝ) (hf : Measurable f)
    (he : ∀ᵐ ω ∂μ,F (I ω) t=f ((I ω).1,scalarStoppedPath t (I ω).2)) :
    AEStronglyMeasurable[MeasurableSpace.comap
      (fun ω => ((J ω).1,scalarStoppedPath t (J ω).2)) inferInstance]
      (fun ω => F (J ω) t) ν := by
  have hs : MeasurableSet {u : ℝ × C(Icc (0:ℝ) T,ℝ) |
      F u t=f (u.1,scalarStoppedPath t u.2)} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp hF)
      (hf.comp (measurable_fst.prodMk ((scalarStoppedPath_continuous t).measurable.comp measurable_snd)))
  have hin : ∀ᵐ u ∂μ.map I,F u t=f (u.1,scalarStoppedPath t u.2) :=
    (ae_map_iff hI.aemeasurable hs).mpr he
  have hout : ∀ᵐ ω ∂ν,F (J ω) t=f ((J ω).1,scalarStoppedPath t (J ω).2) := by
    rw [← hJ.map_eq] at hin
    exact ae_of_ae_map hJ.aemeasurable hin
  exact ⟨fun ω => f ((J ω).1,scalarStoppedPath t (J ω).2),
    (hf.comp (comap_measurable _)).stronglyMeasurable,hout⟩

end
end LSV
