import LSV.ScalarQuadraticVariation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Terminal scalar construction from the original H1 hypotheses: a law
on continuous paths, the prescribed initial distribution, both natural
filtration martingales, and mean-square quadratic variation on every
vanishing-mesh deterministic partition family. No SDE or Brownian motion
is assumed or claimed here. -/
theorem scalarEuler_exists_martingale_quadratic_variation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun z=>z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
      Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
      ∀ (τ : ℕ → ℕ → Icc (0:ℝ) d.T), (∀ n,Monotone (τ n))→∀ (N : ℕ → ℕ)
        (mesh : ℕ → ℝ),(∀ n,0≤mesh n)→Tendsto mesh atTop (𝓝 0)→
        (∀ n,∀ k<N n,(τ n (k+1)).1-(τ n k).1≤mesh n)→
        Tendsto (fun n=>∫ z,((∑ k∈Finset.range (N n),(d.scalarPathCompensated hT.le (τ n (k+1)) z-
              d.scalarPathCompensated hT.le (τ n k) z)^2)-
            (d.scalarPathBracket hT.le (τ n (N n)) z-d.scalarPathBracket hT.le (τ n 0) z))^2
          ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  obtain ⟨P,σ,hσ,hp,h0,hM,hQ,hinc⟩ :=
    d.scalarEuler_exists_martingale_limit hT D DD K hK hD hDD hb hsec hc μ₀
  refine ⟨P,σ,hσ,hp,h0,hM,hQ,?_⟩
  intro τ hτ N mesh hmesh hmesh0 hstep
  exact d.scalarPath_quadratic_variation_tendsto hT.le P
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc) hM hQ
    (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))) (by positivity) hinc τ hτ N mesh hmesh hmesh0 hstep

end OriginalLSVCoefficientValues
end
end LSV
