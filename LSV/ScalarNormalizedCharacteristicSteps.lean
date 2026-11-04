import LSV.ScalarNormalizedFourthMoments
import LSV.MartingaleCharacteristicStep

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The original coefficients and initial law produce the same continuous
normalized martingale, its unit bracket, fourth moments, and tested
characteristic-function step. No Gaussian law is supplied as a hypothesis.
Iteration and the exact Gaussian characteristic identity are not asserted here. -/
theorem scalarEuler_exists_normalized_characteristic_steps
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
      ∃ I : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        Martingale I (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
        (∀ᵐ z ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)), Continuous (fun t => I t z)) ∧
        (∀ t, MemLp (I t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ))) ∧
        (∀ t, Tendsto (fun n => ∫ z,
          (d.scalarNormalizationIntegralProcess hT.le n t z-I t z)^2 ∂(P:Measure _)) atTop (𝓝 0)) ∧
        I ⟨0,⟨le_rfl,hT.le⟩⟩=ᵐ[(P:Measure C(Icc (0:ℝ) d.T,ℝ))] (fun _ => 0) ∧
        Martingale (fun t z => (I t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        ∃ K₄ : ℝ, 0≤K₄ ∧ ∀ s t : Icc (0:ℝ) d.T, s≤t →
          Integrable (fun z => (I t z-I s z)^4) (P:Measure _) ∧
          (∫ z,(I t z-I s z)^4 ∂(P:Measure _))≤K₄*(t.1-s.1)^2 ∧
          ∀ (θ : ℝ) (H : C(Icc (0:ℝ) d.T,ℝ) → ℂ),
            StronglyMeasurable[scalarNaturalPathFiltration d.T s] H →
            ∀ C : ℝ, 0≤C → (∀ z,‖H z‖≤C) →
            ‖(∫ z,Complex.exp (Complex.I*(θ*(I t z-I s z):ℝ))*H z ∂(P:Measure _))-
              (1-(θ:ℂ)^2*((t.1-s.1:ℝ):ℂ)/2)*(∫ z,H z ∂(P:Measure _))‖≤
                4*C*|θ|^3*(Real.sqrt (t.1-s.1)*Real.sqrt (K₄*(t.1-s.1)^2)) := by
  obtain ⟨P,σ,hσ,hp,h0,hM,hQ,I,hI,hIc,hI2,herr,hIz,hIq,K₄,hK₄,hfour⟩ :=
    d.scalarEuler_exists_normalized_unit_bracket_fourth hT D DD K hK hD hDD hb hsec hc μ₀
  refine ⟨P,σ,hσ,hp,h0,hM,hQ,I,hI,hIc,hI2,herr,hIz,hIq,K₄,hK₄,?_⟩
  intro s t hst
  refine ⟨(hfour s t hst).1,(hfour s t hst).2,?_⟩
  intro θ H hH C hC hb
  simpa only [Complex.ofReal_sub] using martingale_unit_bracket_characteristic_step
    (P:Measure C(Icc (0:ℝ) d.T,ℝ)) (scalarNaturalPathFiltration d.T) I hI
    (fun t => t.1) hIq hI2 s t hst K₄ θ (hfour s t hst).1 (hfour s t hst).2 H hH C hC hb

end OriginalLSVCoefficientValues
end
end LSV
