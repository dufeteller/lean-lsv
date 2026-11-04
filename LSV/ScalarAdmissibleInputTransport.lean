import LSV.BrownianSolutionMapTransport

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- From the original H1 data, the constructed canonical weak solution has
a Borel path map usable on every prescribed admissible Brownian space. Its
law, initial state, recovered Brownian and adapted coordinate versions are
proved here. Transfer of the actual Itô completion is a separate remaining
step; this theorem is not labelled as strong existence. -/
theorem scalarEuler_exists_admissible_input_transport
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
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),
      P.map (fun z => z ⟨0,le_rfl,hT.le⟩)=μ₀ ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id ∧
        ∃ F : ℝ × C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),Measurable F ∧
          ∃ C : Ω → C(Icc (0:ℝ) d.T,ℝ),Measurable C ∧
            (∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) ∧
            HasLaw (fun ω => F (ξ ω,C ω)) (P:Measure _) ν ∧
            (∀ᵐ ω ∂ν,F (ξ ω,C ω) ⟨0,le_rfl,hT.le⟩=ξ ω) ∧
            (∀ᵐ ω ∂ν,∀ t,W t (F (ξ ω,C ω))=V t ω) ∧
            (∀ t,AEStronglyMeasurable[𝒢 t] (fun ω => F (ξ ω,C ω) t) ν) := by
  obtain ⟨P,hP0,W,hW,hS,B,hB,hbe,F,hF,he,hpast⟩ :=
    d.scalarEuler_exists_measurable_solution_map hT D DD K hK hD hDD hb hsec hc μ₀
  obtain ⟨C,hC,hce⟩ := exists_measurable_continuous_path_version ν d.T V
    (fun t => ((hV.stronglyAdapted t).mono (𝒢.le t)).measurable) hV.continuous_ae
  have hP0law : HasLaw (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,le_rfl,hT.le⟩)
      (μ₀:Measure ℝ) (P:Measure _) := by
    refine ⟨(ContinuousMap.measurable_eval _).aemeasurable,?_⟩
    have hh := congrArg (fun Q : ProbabilityMeasure ℝ => (Q:Measure ℝ)) hP0
    simpa only [ProbabilityMeasure.toMeasure_map] using hh
  exact ⟨P,hP0,W,hW,hS,F,hF,C,hC,hce,
    brownian_solution_map_transport d.T hT.le P W hW B hB hbe F hF he hpast
      ν 𝒢 ξ hξ (hP0law.identDistrib hξlaw) V hV C hC hce⟩

end OriginalLSVCoefficientValues
end
end LSV
