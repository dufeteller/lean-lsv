import LSV.ScalarFokkerPlanckUniqueness
import LSV.ScalarEulerMarginalFokkerPlanck
import LSV.ScalarWholeSequenceConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The SAME continuous-path Euler limit carrying the constructed Brownian
motion and Itô solution has the analytic target marginals. Consequently the
whole family of recentered scalar circle laws converges to those actual SDE
marginals, uniformly in time against bounded continuous tests. The analytic
density envelope transfers by proved equality of laws. No density or moment
hypothesis on the initial probability, and no density assumption on the
stochastic curve, is added. -/
theorem scalarEuler_exists_identified_analytic_curve
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) (μ₀.map Prod.fst))
        atTop (𝓝 P) ∧
      scalarPathMarginal d.T hT.le P 0=μ₀.map Prod.fst ∧
      HasScalarScoreDensityCurve (scalarPathMarginal d.T hT.le P) d.a d.T ∧
      (∀ f : ℝ →ᵇ ℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t t.property:Measure ℝ))
        (fun t=>∫ x,f x ∂(scalarPathMarginal d.T hT.le P t.1:Measure ℝ)) atTop) ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z=>(W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id := by
  obtain ⟨q,hqD,hq0,_,hqlim⟩ :=
    d.scalarCenteredLaw_exists_whole_sequence_limit hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  obtain ⟨P,σ,hσ,hPlim,hP0,hPcont,hPeq,W,hWB,hWM,hW2,hWQ,hIto⟩ :=
    d.scalarEuler_exists_ito_fokkerPlanck hT D DD K hK hD hDD hb hsec hc (μ₀.map Prod.fst)
  obtain ⟨hq,p,hp,hp0,C,hC,hps,hqe⟩ := hqD
  have hPE : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t∈Icc 0 d.T,
      (∫ x,f x ∂(scalarPathMarginal d.T hT.le P t:Measure ℝ))=
        (∫ x,f x ∂(scalarPathMarginal d.T hT.le P 0:Measure ℝ))+
        ∫ s in 0..t,∫ x,d.a (s,x)/2*(deriv (deriv f) x-deriv f x)
          ∂(scalarPathMarginal d.T hT.le P s:Measure ℝ) := by
    intro f hf hk t ht
    simpa only [hP0] using hPeq ⟨t,ht⟩ f hf hk
  have hEq : ∀ t∈Icc 0 d.T,scalarPathMarginal d.T hT.le P t=q t :=
    scalar_fokkerPlanck_probability_curve_unique
      (scalarPathMarginal d.T hT.le P) q hPcont hq d.a d.a_measurable
      d.T d.amin d.amax hT d.amin_pos d.a_bounds hPE hqe (hP0.trans hq0.symm)
  refine ⟨P,σ,hσ,hPlim,hP0,⟨hPcont,p,hp,hp0,C,hC,?_,hPE⟩,?_,W,hWB,hWM,hW2,hWQ,hIto⟩
  · intro t ht
    rw [hEq t ⟨ht.1.le,ht.2⟩]
    exact hps t ht
  · intro f
    have he : (fun t : Icc (0:ℝ) d.T=>∫ x,f x ∂(scalarPathMarginal d.T hT.le P t.1:Measure ℝ))=
        (fun t : Icc (0:ℝ) d.T=>∫ x,f x ∂(q t.1:Measure ℝ)) := by
      funext t
      rw [hEq t t.property]
    rw [he]
    exact hqlim f

end OriginalLSVCoefficientValues
end
end LSV
