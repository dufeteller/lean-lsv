import LSV.ScalarNormalizedFourthMoments
import LSV.FiniteHorizonBrownian

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Original H1 data and an arbitrary initial probability produce a Brownian
motion on the same Euler-limit path space. It is the actual L2 limit of the
normalizing integrals, not an independent auxiliary Brownian motion. No
initial moment, time continuity, or Gaussian-increment hypothesis is added.
The inverse stochastic integration identity is a separate next step. -/
theorem scalarEuler_exists_normalized_brownian
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n => d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun z => z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
      Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        (∀ t,Tendsto (fun n => ∫ z,
          (d.scalarNormalizationIntegralProcess hT.le n t z-W t z)^2 ∂(P:Measure _)) atTop (𝓝 0)) ∧
        Martingale (fun t z => (W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) := by
  obtain ⟨P,σ,hσ,hp,h0,hM,hQ,W,hW,hWc,hW2,herr,hWz,hWq,K₄,hK₄,hfour⟩ :=
    d.scalarEuler_exists_normalized_unit_bracket_fourth hT D DD K hK hD hDD hb hsec hc μ₀
  exact ⟨P,σ,hσ,hp,h0,hM,hQ,W,
    finiteHorizonBrownian_of_unit_bracket_fourth d.T hT.le (P:Measure _)
      (scalarNaturalPathFiltration d.T) W hW hWc hWz hWq hW2 K₄ hK₄ hfour,
    hW,hW2,herr,hWq⟩

end OriginalLSVCoefficientValues
end
end LSV
