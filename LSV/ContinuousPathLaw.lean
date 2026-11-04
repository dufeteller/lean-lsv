import LSV.ContinuousPathReconstruction
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A measurable decoder from the coordinate process to continuous paths.
It only reads a countable dense subset and is arbitrary on incompatible data. -/
theorem continuousPath_process_decoder (T : ℝ) :
    ∃ R : (Icc (0:ℝ) T → ℝ) → C(Icc (0:ℝ) T,ℝ),Measurable R ∧
      ∀ f : C(Icc (0:ℝ) T,ℝ),R (fun t => f t)=f := by
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) T)
  obtain ⟨R,hR,hRe⟩ := continuousPath_measurable_decoder T S hSc hSd
  exact ⟨fun u => R (fun s:S => u s.val),
    hR.comp (Measurable.of_eval (fun s => measurable_pi_apply s.val)),hRe⟩

/-- Equality in law of coordinate processes gives equality in law of their
measurable continuous-path versions. No ambient completeness is assumed. -/
theorem continuousPath_identDistrib_of_versions {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    (T : ℝ) (U : Ω → (Icc (0:ℝ) T → ℝ)) (V : Ω' → (Icc (0:ℝ) T → ℝ))
    (hUV : IdentDistrib U V μ ν)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=U ω t)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V ω t) : IdentDistrib B C μ ν := by
  obtain ⟨R,hR,hRe⟩ := continuousPath_process_decoder T
  have heB : B=ᵐ[μ](R ∘ U) := by
    filter_upwards [hb] with ω hω
    exact (hRe (B ω)).symm.trans (congrArg R (funext hω))
  have heC : C=ᵐ[ν](R ∘ V) := by
    filter_upwards [hc] with ω hω
    exact (hRe (C ω)).symm.trans (congrArg R (funext hω))
  exact (IdentDistrib.of_ae_eq hB.aemeasurable heB).trans
    ((hUV.comp hR).trans (IdentDistrib.of_ae_eq hC.aemeasurable heC).symm)

/-- Independence of a coordinate process transfers to a continuous-path
version using the measurable decoder. -/
theorem indepFun_continuousPath_of_version {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω) (T : ℝ)
    (ξ : Ω → E) (U : Ω → (Icc (0:ℝ) T → ℝ)) (hi : IndepFun ξ U μ)
    (B : Ω → C(Icc (0:ℝ) T,ℝ))
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=U ω t) : IndepFun ξ B μ := by
  obtain ⟨R,hR,hRe⟩ := continuousPath_process_decoder T
  have he : (R ∘ U)=ᵐ[μ]B := by
    filter_upwards [hb] with ω hω
    exact (congrArg R (funext hω)).symm.trans (hRe (B ω))
  exact (hi.comp (_mγ := (inferInstance : MeasurableSpace E))
    (_mγ' := (inferInstance : MeasurableSpace C(Icc (0:ℝ) T,ℝ)))
    measurable_id hR).congr Filter.EventuallyEq.rfl he

end
end LSV
