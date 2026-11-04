import LSV.ActualFactorLawWeakEquation
import LSV.Classical.FactorGeneratorClosure

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The factor law of the ACTUAL constructed joint curve satisfies the
one-dimensional autonomous weak equation. No separate scalar factor law or
uniqueness of that scalar equation is assumed. -/
theorem actual_factor_law_weak_equation (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (h : C(UnitAddCircle,ℝ))
    (hχ : ContDiff ℝ ∞ (fun y : ℝ => h ((y/g.initial.Ly : ℝ) : UnitAddCircle)))
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hT : β g.T=0) :
    (∫ t, ∫ z, β' t*h z ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T)+
    (∫ t, ∫ z, β t*scalarFactorGenerator g (fun y => h ((y/g.initial.Ly : ℝ) : UnitAddCircle)) (t,z)
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T)+
    β 0*(∫ z, h z ∂(S.torusFactorLaw hg L 0 : Measure UnitAddCircle))=0 := by
  let χ : ℝ → ℝ := fun y => h ((y/g.initial.Ly : ℝ) : UnitAddCircle)
  let φ : ℝ × ℝ → ℝ := fun z => χ z.2
  have hφ : ContDiff ℝ ∞ φ := hχ.comp contDiff_snd
  have hp : PeriodicXY φ g.initial.Lx g.initial.Ly := by
    constructor
    · intro y x; rfl
    · intro x y
      change h (((y+g.initial.Ly)/g.initial.Ly : ℝ) : UnitAddCircle)=h ((y/g.initial.Ly : ℝ) : UnitAddCircle)
      simp [add_div,div_self (ne_of_gt g.initial.hLy)]
  obtain ⟨f,hf,heq⟩ := S.actual_torus_iterated_law_weak_equation hg L φ hφ hp β β' K hβ hβ' hd hT
  let F : C(UnitAddTorus (Fin 2),ℝ) := ⟨fun z => h (z 1),h.continuous.comp (continuous_apply 1)⟩
  have hef : f=F := by
    apply ContinuousMap.ext
    have he := torus_function_eq_of_lifts_eq g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy f F
      (fun z => hf z)
    exact congrFun he
  rw [hef] at heq
  have htime : (∫ t, ∫ z, β' t*F z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)=
      ∫ t, ∫ z, β' t*h z ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T := by
    apply integral_congr_ae
    exact ae_of_all _ (fun t => (S.torusFactorLaw_integral hg L t (fun z => β' t*h z)
      (measurable_const.mul h.continuous.measurable)).symm)
  have hG := scalarFactorGenerator_measurable hg χ hχ
  have hgen : (∫ t, ∫ z, β t*S.torusGenerator L φ (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)=
      ∫ t, ∫ z, β t*scalarFactorGenerator g χ (t,z) ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T := by
    apply integral_congr_ae
    refine ae_of_all _ (fun t => ?_)
    have hm : Measurable (fun z => β t*scalarFactorGenerator g χ (t,z)) :=
      measurable_const.mul (hG.comp (measurable_const.prodMk measurable_id))
    have hmap := S.torusFactorLaw_integral hg L t _ hm
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hmap.symm
    exact congrArg (fun a : ℝ => β t*a) (S.torusGenerator_factor_closure L χ hχ (t,z))
  have hini : (∫ z, F z ∂(g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=
      ∫ z, h z ∂(S.torusFactorLaw hg L 0 : Measure UnitAddCircle) := by
    have hh := S.torusFactorLaw_integral hg L 0 h h.continuous.measurable
    rw [S.torusLawReal_initial_eq hg L] at hh
    exact hh.symm
  rw [htime,hgen,hini] at heq
  exact heq
end ClassicalSelectedFiniteDensitySequence
end
end LSV
