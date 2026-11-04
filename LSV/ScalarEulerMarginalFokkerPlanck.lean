import LSV.ScalarEulerFokkerPlanck
import LSV.ScalarPathMarginalEquation
import LSV.ScalarItoSolution

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

section OriginalRegularity
variable (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
  (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
  (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T}, |D z|+|DD z|≤K)
  (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
    HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
  (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
include hK hD hDD hb hsec hc

/-- The actual marginals of every subsequential Euler limit satisfy the
original Fokker--Planck equation for every compact smooth test. Neither a
density nor integrability of the initial position is assumed. -/
theorem scalarEuler_limit_marginal_equation
    (μ₀ : ProbabilityMeasure ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hp : Tendsto (fun n => d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀)
      atTop (𝓝 P))
    (t : Icc (0:ℝ) d.T) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x,φ x ∂(scalarPathMarginal d.T hT.le P t.1:Measure ℝ))=
      (∫ x,φ x ∂(scalarPathMarginal d.T hT.le P 0:Measure ℝ))+
        ∫ s in 0..t.1,∫ x,d.a (s,x)/2*(deriv (deriv φ) x-deriv φ x)
          ∂(scalarPathMarginal d.T hT.le P s:Measure ℝ) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hφ).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  let g := fun x => deriv (deriv φ) x-deriv φ x
  have hg : Continuous g := h₂.continuous.sub h₁.continuous
  obtain ⟨B,hB⟩ := hg.bounded_above_of_compact_support (hk.deriv.deriv.sub hk.deriv)
  obtain ⟨C,hC⟩ := hφ.continuous.bounded_above_of_compact_support hk
  exact d.scalarPathMarginal_original_equation hT.le P t g hg.measurable B
    (fun x => by simpa only [Real.norm_eq_abs] using hB x)
    φ hφ.continuous.measurable C (fun x => by simpa only [Real.norm_eq_abs] using hC x)
    (d.scalarEuler_limit_compact_test_identity hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hp t φ hφ hk)

/-- One and the same constructed Euler limit carries the Brownian motion,
the verified Itô solution and the narrowly continuous Fokker--Planck curve.
The subsequence witness is retained for later identifications. -/
theorem scalarEuler_exists_ito_fokkerPlanck (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n => d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀)
        atTop (𝓝 P) ∧
      scalarPathMarginal d.T hT.le P 0=μ₀ ∧
      Continuous (scalarPathMarginal d.T hT.le P) ∧
      (∀ (t : Icc (0:ℝ) d.T) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x,φ x ∂(scalarPathMarginal d.T hT.le P t.1:Measure ℝ))=
          (∫ x,φ x ∂(μ₀:Measure ℝ))+
            ∫ s in 0..t.1,∫ x,d.a (s,x)/2*(deriv (deriv φ) x-deriv φ x)
              ∂(scalarPathMarginal d.T hT.le P s:Measure ℝ)) ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z => (W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id := by
  obtain ⟨P,σ,hσ,hP,h0,W,J,hWB,hW,hW2,hWQ,hJ,hJM,hJc,heq⟩ :=
    d.scalarEuler_exists_weak_sde hT D DD K hK hD hDD hb hsec hc μ₀
  have h0' : scalarPathMarginal d.T hT.le P 0=μ₀ := by
    rw [scalarPathMarginal_of_mem d.T hT.le P ⟨0,le_rfl,hT.le⟩]
    exact h0
  have he : J=d.scalarPathCompensated hT.le := by
    funext t z
    have h := heq z t
    rw [scalarPathCompensated,d.scalarPathBracket_eq_integral_original]
    linarith
  rw [he] at hJ
  refine ⟨P,σ,hσ,hP,h0',scalarPathMarginal_continuous d.T hT.le P,?_,
    W,hWB,hW,hW2,hWQ,measurable_id,?_,hJ⟩
  · intro t φ hφ hk
    simpa only [h0'] using
      d.scalarEuler_limit_marginal_equation hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hP t φ hφ hk
  · intro t
    apply scalarPathPast_stronglyMeasurable t _ (by fun_prop)
    intro z w hw
    exact hw t le_rfl

end OriginalRegularity
end OriginalLSVCoefficientValues
end
end LSV
