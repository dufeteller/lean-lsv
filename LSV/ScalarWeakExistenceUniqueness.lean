import LSV.ScalarSDEPathwiseUniqueness
import LSV.FiniteHorizonBrownianMartingales

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Pathwise uniqueness from H1, for two continuous solutions driven by
the same Brownian motion and having the same initial value. Brownian
martingale and square-martingale properties are conclusions of its law,
not additional assumptions. -/
theorem scalarSDE_pathwise_unique_of_brownian
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (X Y : Ω → C(Icc (0:ℝ) d.T,ℝ))
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩) : X=ᵐ[μ]Y :=
  scalarSDE_pathwise_unique (hT:=hT) D DD K hK hD hDD hb hsec hc
    hX hY hW.martingale hW.square_martingale hW.memLp_two h0

/-- Weak existence and pathwise uniqueness for the SAME constructed
solution. This theorem does not claim strong existence or uniqueness in
law: the measurable construction from (initial state, Brownian path)
still has to be proved. -/
theorem scalarEuler_exists_pathwise_unique_solution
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
        ∀ Y : C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),
          d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W Y →
          (∀ᵐ z ∂(P:Measure _),Y z ⟨0,⟨le_rfl,hT.le⟩⟩=z ⟨0,⟨le_rfl,hT.le⟩⟩) →
          Y=ᵐ[(P:Measure _)]id := by
  obtain ⟨P,h0,W,hWB,hW,hW2,hWQ,hX⟩ :=
    d.scalarEuler_exists_ito_solution hT D DD K hK hD hDD hb hsec hc μ₀
  refine ⟨P,h0,W,hWB,hX,fun Y hY hY0 => ?_⟩
  exact d.scalarSDE_pathwise_unique_of_brownian hT D DD K hK hD hDD hb hsec hc
    (P:Measure C(Icc (0:ℝ) d.T,ℝ)) (scalarNaturalPathFiltration d.T) W hWB Y id hY hX hY0

end OriginalLSVCoefficientValues
end
end LSV
