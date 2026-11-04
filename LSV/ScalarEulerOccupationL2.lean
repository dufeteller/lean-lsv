import LSV.ScalarEulerMarginalFokkerPlanck
import LSV.ScalarCurveOccupationL2
import LSV.ScalarOccupationDensitySlices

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

/-- Every actual Euler limit has an L2 occupation density, with the sharp
energy budget supplied by the resolvent estimate. The same Borel density
represents its time marginals almost everywhere. -/
theorem scalarEuler_limit_occupation_L2
    (μ₀ : ProbabilityMeasure ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hp : Tendsto (fun n => d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀)
      atTop (𝓝 P)) :
    ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z,0≤p z) ∧
      Integrable p ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
      MemLp p 2 ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
      scalarPathOccupation d.T hT.le P=((volume.restrict (Ioc 0 d.T)).prod volume).withDensity
        (fun z => ENNReal.ofReal (p z)) ∧
      (∫ z,p z^2 ∂((volume.restrict (Ioc 0 d.T)).prod volume))≤(1/2+d.amax*d.T)/d.amin ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
        MemLp (fun x => p (t,x)) 2 volume ∧ Integrable (fun x => p (t,x)) ∧
        (∫ x,p (t,x))=1 ∧
        (scalarPathMarginal d.T hT.le P t:Measure ℝ)=
          volume.withDensity (fun x => ENNReal.ofReal (p (t,x)))) := by
  let q := scalarPathMarginal d.T hT.le P
  have hq : Continuous q := scalarPathMarginal_continuous d.T hT.le P
  have heq : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 d.T,(∫ x,f x ∂(q t:Measure ℝ))=(∫ x,f x ∂(q 0:Measure ℝ))+
        ∫ s in 0..t,∫ x,d.a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s:Measure ℝ) := by
    intro f hf hk t ht
    exact d.scalarEuler_limit_marginal_equation hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hp ⟨t,ht⟩ f hf hk
  obtain ⟨p,hpm,hp0,hp1,hp2,hpden,hpB⟩ := scalar_curve_occupation_exists_L2_density q hq
    d.a d.a_measurable d.T d.amin d.amax hT d.amin_pos d.a_bounds heq
  have hs := scalarCurveOccupation_l2_density_slices d.T q hq p hpm hp2 (ae_of_all _ hp0) hpden
  refine ⟨p,hpm,hp0,hp1,hp2,?_,hpB,?_⟩
  · exact (scalarPathOccupation_eq_curve d.T hT.le P).trans hpden
  · filter_upwards [hs] with t ht
    exact ⟨ht.1,ht.2.1,ht.2.2.2.1,ht.2.2.2.2⟩

/-- Scalar weak existence, the original marginal PDE and the L2 occupation
estimate all hold for one constructed P and Brownian motion. Only H1 and an
arbitrary initial probability are premises; density, initial moments and
Gaussian bounds are not assumed. -/
theorem scalarEuler_exists_ito_occupation_L2 (μ₀ : ProbabilityMeasure ℝ) :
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
      (∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z => (W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id) ∧
      ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z,0≤p z) ∧
        Integrable p ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
        MemLp p 2 ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
        scalarPathOccupation d.T hT.le P=((volume.restrict (Ioc 0 d.T)).prod volume).withDensity
          (fun z => ENNReal.ofReal (p z)) ∧
        (∫ z,p z^2 ∂((volume.restrict (Ioc 0 d.T)).prod volume))≤(1/2+d.amax*d.T)/d.amin ∧
        (∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
          MemLp (fun x => p (t,x)) 2 volume ∧ Integrable (fun x => p (t,x)) ∧
          (∫ x,p (t,x))=1 ∧
          (scalarPathMarginal d.T hT.le P t:Measure ℝ)=
            volume.withDensity (fun x => ENNReal.ofReal (p (t,x)))) := by
  obtain ⟨P,σ,hσ,hP,h0,hq,heq,hW⟩ :=
    d.scalarEuler_exists_ito_fokkerPlanck hT D DD K hK hD hDD hb hsec hc μ₀
  exact ⟨P,σ,hσ,hP,h0,hq,heq,hW,
    d.scalarEuler_limit_occupation_L2 hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hP⟩

end OriginalRegularity
end OriginalLSVCoefficientValues
end
end LSV
