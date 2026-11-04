import LSV.ScalarAdmissibleInputTransport
import LSV.RelativeCompletedFiltration
import LSV.UniformGridItoTransport

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An adapted continuous-path variable is measurable into the canonical
past sigma-algebra at each time. -/
theorem scalarPath_measurable_past_of_stronglyAdapted {Ω : Type*}
    [MeasurableSpace Ω] (T : ℝ)
    (𝒢 : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0:ℝ) T,ℝ))
    (ha : StronglyAdapted 𝒢 (fun t ω => X ω t)) (t : Icc (0:ℝ) T) :
    Measurable[𝒢 t,scalarNaturalPathFiltration T t] X := by
  rw [scalarNaturalPathFiltration_eq_comap,measurable_comap_iff]
  apply (@ContinuousMap.measurable_iff_eval (Icc (0:ℝ) T) ℝ _ _ _ _ _ _ _ _
    Ω (𝒢 t) (scalarStoppedPath t ∘ X)).mpr
  intro u
  exact ((ha (min u t)).mono (𝒢.mono (min_le_right u t))).measurable

namespace OriginalLSVCoefficientValues

/-- The scalar SDE, including its actual completed stochastic integral,
transfers along an adapted path map with the right law and recovered noise. -/
theorem scalarItoSolution_pullback
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : FiniteHorizonBrownian d.T hT (P:Measure _) (scalarNaturalPathFiltration d.T) W)
    (hS : d.IsScalarItoSolution hT (P:Measure _) (scalarNaturalPathFiltration d.T) W id)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0:ℝ) d.T,ℝ)) (hX : Measurable X)
    (hlaw : HasLaw X (P:Measure _) ν) (ha : StronglyAdapted 𝒢 (fun t ω => X ω t))
    (V : Icc (0:ℝ) d.T → Ω → ℝ) (hnoise : ∀ᵐ ω ∂ν,∀ t,W t (X ω)=V t ω) :
    d.IsScalarItoSolution hT ν 𝒢 V X := by
  refine ⟨hX,ha,?_⟩
  exact hS.integral.pullback
    (fun t => ((hW.stronglyAdapted t).mono ((scalarNaturalPathFiltration d.T).le t)).measurable)
    X hX hlaw (scalarPath_measurable_past_of_stronglyAdapted d.T 𝒢 X ha) V hnoise

/-- Strong existence under the original H1 assumptions, for any prescribed
Brownian input and any initial probability law. The solution is a Borel
function of the initial value and Brownian path and solves the actual SDE in
the relative completed filtration. This augmentation is constructed explicitly;
the ambient measure need not be complete, and no initial moment is assumed. -/
theorem scalarSDE_exists_strong_solution
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (hξ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] ξ)
    (hξlaw : HasLaw ξ (μ₀:Measure ℝ) ν)
    (V : Icc (0:ℝ) d.T → Ω → ℝ) (hV : FiniteHorizonBrownian d.T hT.le ν 𝒢 V) :
    ∃ F : ℝ × C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),Measurable F ∧
      ∃ C : Ω → C(Icc (0:ℝ) d.T,ℝ),Measurable C ∧
        (∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) ∧
        FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢) V ∧
        d.IsScalarItoSolution hT.le ν (relativeCompletedFiltration ν 𝒢) V
          (fun ω => F (ξ ω,C ω)) ∧
        (∀ᵐ ω ∂ν,F (ξ ω,C ω) ⟨0,le_rfl,hT.le⟩=ξ ω) := by
  obtain ⟨P,hP0,W,hW,hS,F,hF,C,hC,hce,hlaw,hinit,hnoise,ha⟩ :=
    d.scalarEuler_exists_admissible_input_transport hT D DD K hK hD hDD hb hsec hc
      μ₀ ν 𝒢 ξ hξ hξlaw V hV
  have hX : Measurable (fun ω => F (ξ ω,C ω)) :=
    hF.comp ((hξ.mono (𝒢.le _) le_rfl).prodMk hC)
  have ha' := stronglyAdapted_relativeCompleted_of_ae ν 𝒢
    (fun t ω => F (ξ ω,C ω) t)
    (fun t => (ContinuousMap.measurable_eval t).comp hX) ha
  exact ⟨F,hF,C,hC,hce,hV.relativeCompleted,
    scalarItoSolution_pullback P W hW hS ν (relativeCompletedFiltration ν 𝒢)
      _ hX hlaw ha' V hnoise,hinit⟩

end OriginalLSVCoefficientValues
end
end LSV
