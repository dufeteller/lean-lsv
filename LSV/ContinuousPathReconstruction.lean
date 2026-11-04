import LSV.ScalarNaturalPathFiltration
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A continuous real path is recovered measurably from its values on any
countable dense set. The decoder has arbitrary values on incompatible data. -/
theorem continuousPath_measurable_decoder (T : ℝ)
    (S : Set (Icc (0:ℝ) T)) (hSc : S.Countable) (hSd : Dense S) :
    ∃ R : (S → ℝ) → C(Icc (0:ℝ) T,ℝ), Measurable R ∧
      ∀ f : C(Icc (0:ℝ) T,ℝ), R (fun s:S => f s.val)=f := by
  letI : Countable S := hSc.to_subtype
  let ev : C(Icc (0:ℝ) T,ℝ) → (S → ℝ) := fun f s => f s.val
  have hm : Measurable ev := Measurable.of_eval (fun s => ContinuousMap.measurable_eval s.val)
  have hi : Function.Injective ev := by
    intro f g hfg
    apply ContinuousMap.ext
    intro t
    have he : EqOn f g S := fun s hs => congrFun hfg ⟨s,hs⟩
    exact he.closure f.continuous g.continuous (hSd t)
  have he := hm.measurableEmbedding hi
  exact ⟨he.invFun,he.measurable_invFun,he.leftInverse_invFun⟩

/-- A coordinate-measurable process with almost surely continuous paths
has a measurable continuous-path representative, equal at all times on
one common event of full measure. No completeness of the measure is used. -/
theorem exists_measurable_continuous_path_version {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : ℝ) (W : Icc (0:ℝ) T → Ω → ℝ)
    (hW : ∀ t,Measurable (W t))
    (hc : ∀ᵐ ω ∂μ,Continuous (fun t => W t ω)) :
    ∃ B : Ω → C(Icc (0:ℝ) T,ℝ), Measurable B ∧
      ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω := by
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) T)
  obtain ⟨R,hR,hRe⟩ := continuousPath_measurable_decoder T S hSc hSd
  refine ⟨fun ω => R (fun s:S => W s.val ω),
    hR.comp (Measurable.of_eval (fun s => hW s.val)),?_⟩
  filter_upwards [hc] with ω hω
  have he := hRe ⟨fun t => W t ω,hω⟩
  exact fun t => congrArg (fun f : C(Icc (0:ℝ) T,ℝ) => f t) he

/-- Coordinatewise almost-sure measurable factorization upgrades to a
single factorization of the entire continuous path. The countable dense
set, not an uncountable intersection of full-measure events, is used. -/
theorem exists_measurable_continuous_path_factor {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω) (T : ℝ)
    (I : Ω → E) (X : Ω → C(Icc (0:ℝ) T,ℝ))
    (hf : ∀ t,∃ f : E → ℝ,Measurable f ∧
      (fun ω => X ω t)=ᵐ[μ](fun ω => f (I ω))) :
    ∃ F : E → C(Icc (0:ℝ) T,ℝ),Measurable F ∧ X=ᵐ[μ](F ∘ I) := by
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) T)
  letI : Countable S := hSc.to_subtype
  obtain ⟨R,hR,hRe⟩ := continuousPath_measurable_decoder T S hSc hSd
  choose f hfm hfe using fun s:S => hf s.val
  refine ⟨fun u => R (fun s:S => f s u),
    hR.comp (Measurable.of_eval hfm),?_⟩
  have he : ∀ᵐ ω ∂μ,∀ s:S,X ω s.val=f s (I ω) := ae_all_iff.mpr hfe
  filter_upwards [he] with ω hω
  have hd := hRe (X ω)
  have harg : (fun s:S => X ω s.val)=(fun s:S => f s (I ω)) := funext hω
  rw [harg] at hd
  exact hd.symm

end
end LSV
