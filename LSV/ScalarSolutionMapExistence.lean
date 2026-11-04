import LSV.ScalarMeasurableSolutionMap

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- H1 and an arbitrary initial probability law produce a weak solution
whose entire path is a Borel function of its initial state and Brownian
path. Past-only coordinate versions are proved, not assumed. This statement
does not yet transport the SDE to every prescribed Brownian space. -/
theorem scalarEuler_exists_measurable_solution_map
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),
      P.map (fun z => z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id ∧
        ∃ B : C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
          (∀ᵐ z ∂(P:Measure _),∀ t,B z t=W t z) ∧
          ∃ F : ℝ × C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),Measurable F ∧
            (∀ᵐ z ∂(P:Measure _),F (z ⟨0,⟨le_rfl,hT.le⟩⟩,B z)=z) ∧
            ∀ t,∃ f : ℝ × C(Icc (0:ℝ) d.T,ℝ) → ℝ,Measurable f ∧
              (∀ᵐ z ∂(P:Measure _),F (z ⟨0,⟨le_rfl,hT.le⟩⟩,B z) t=
                f (z ⟨0,⟨le_rfl,hT.le⟩⟩,scalarStoppedPath t (B z))) := by
  obtain ⟨P,h0,W,hW,hJ,e,he0,het,he⟩ :=
    d.scalarEuler_exists_driven_approximation hT D DD K hK hD hDD hb hsec hc μ₀
  have hX : d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id := by
    refine ⟨measurable_id,?_,hJ⟩
    intro t
    exact scalarPathPast_stronglyMeasurable t _ (by fun_prop) (fun z w hw => hw t le_rfl)
  exact ⟨P,h0,W,hW,hX,d.scalarEuler_measurable_solution_map hT P W hW e het he⟩

end OriginalLSVCoefficientValues
end
end LSV
