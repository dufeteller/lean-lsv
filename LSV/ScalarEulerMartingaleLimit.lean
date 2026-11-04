import LSV.ScalarEulerLimitMartingaleTests
import LSV.ScalarContinuousPastMartingale
import LSV.ScalarPathBracketProperties

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

section OriginalRegularity
variable (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
  (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
  (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
  (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
    HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
  (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
include hK hD hDD hb hsec hc

/-- The two actual martingales under every subsequential Euler limit, for
the natural coordinate filtration. Integrability is proved from increment
moments and never from a moment assumption on the initial distribution. -/
theorem scalarEuler_limit_martingales (μ₀ : ProbabilityMeasure ℝ)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hp : Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P)) :
    Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
    Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
  have hM := d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc
  have hA := d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc
  have hQ := d.scalarPathSquareCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc
  let C := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))
  have hinc := continuousPath_fourth_moment_limit P _ hp C (fun n=>
    d.scalarEulerContinuousLaw_fourth_moment (σ n+1) (d.scalarEulerMesh (σ n))
      (d.scalarEulerMesh_pos hT (σ n)) (d.scalarEulerMesh_covers (σ n)).ge μ₀)
  have hi (t : Icc (0:ℝ) d.T) : MemLp (d.scalarPathCompensated hT.le t) 2
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
    have hx := hinc ⟨0,⟨le_rfl,hT.le⟩⟩ t
    simp only [sub_zero] at hx
    have hm := d.scalarPathCompensated_fourth_bound hT.le P t (hA t) (C*t.1^2)
      (by dsimp [C]; positivity) hx
    exact (fourth_error_lower_moments _ _ (hM t).measurable _ (by dsimp [C]; positivity) hm).1
  have hiA (t : Icc (0:ℝ) d.T) : Integrable (d.scalarPathBracket hT.le t)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
    apply Integrable.mono' (integrable_const (d.T*d.amax)) (hA t).aestronglyMeasurable
    exact ae_of_all _ (fun z=>d.scalarPathBracket_bound hT.le t z)
  have hz := d.scalarEuler_limit_past_martingale_identities hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hp
  constructor
  · exact scalarPath_martingale_of_continuous_past_tests d.T P _ hM (d.scalarPathCompensated_past hT.le)
      (fun t=>(hi t).integrable (by norm_num)) (fun s t hst F hF=>(hz s t hst F hF).1)
  · exact scalarPath_martingale_of_continuous_past_tests d.T P _ hQ (d.scalarPathSquareCompensated_past hT.le)
      (fun t=>(hi t).integrable_sq.sub (hiA t)) (fun s t hst F hF=>(hz s t hst F hF).2)

/-- A continuous-path law with the original initial distribution, coordinate
martingale, and its exact quadratic compensator, constructed from the actual
Euler kernels under H1. Brownian reconstruction is not part of this theorem. -/
theorem scalarEuler_exists_martingale_limit (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun z=>z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
      Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ)) ∧
      (∀ s t : Icc (0:ℝ) d.T,
        (∫⁻ z,ENNReal.ofReal ((z t-z s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
          ENNReal.ofReal (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*(t.1-s.1)^2)) := by
  obtain ⟨P,σ,hσ,hp,h0,hm⟩ := d.scalarEuler_exists_continuous_path_limit hT μ₀
  have hmart := d.scalarEuler_limit_martingales hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hp
  exact ⟨P,σ,hσ,hp,h0,hmart.1,hmart.2,hm⟩

end OriginalRegularity
end OriginalLSVCoefficientValues
end
end LSV
