import LSV.ScalarEulerAnalyticIdentification
import LSV.ScalarFrozenDuhamel
import LSV.ScalarLipschitzRepresentative

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The family of genuinely derived truncated frozen-kernel identities. -/
def HasScalarFrozenDuhamelCurve (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ)
    (T : ℝ) : Prop :=
  ∀ R t y : ℝ,0≤R → R<t → t≤T →
    (∫ x,scalarTerminalFrozenGaussian a R t x y ∂(q R:Measure ℝ))=
      (∫ x,scalarTerminalFrozenGaussian a 0 t x y ∂(q 0:Measure ℝ))+
        ∫ s in 0..R,∫ x,scalarTerminalDefect a s t x y ∂(q s:Measure ℝ)

theorem HasScalarScoreDensityCurve.frozenDuhamel
    {q : ℝ → ProbabilityMeasure ℝ} {a : ℝ × ℝ → ℝ} {T : ℝ}
    (h : HasScalarScoreDensityCurve q a T) (ha : Measurable a)
    (lo hi : ℝ) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 T,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi) :
    HasScalarFrozenDuhamelCurve q a T := by
  obtain ⟨hq,p,hp,hp0,C,hC,hps,heq⟩ := h
  intro R t y hR hRt ht
  exact scalar_curve_terminalFrozen_identity q hq a ha R t y lo hi hR hRt hlo
    (fun s hs x=>hb s ⟨hs.1,hs.2.trans ht⟩ x)
    (fun f hf hk s hs=>heq f hf hk s ⟨hs.1,hs.2.trans (hRt.le.trans ht)⟩)

/-- Exactly the same density and probability curve solve the equation for
the derived all-time Lipschitz representative. Only a null set of times
has been changed, and generator invariance was proved separately. -/
theorem HasScalarScoreDensityCurve.lipschitzRepresentative
    {q : ℝ → ProbabilityMeasure ℝ} {a : ℝ × ℝ → ℝ} {T lo hi : ℝ} {K : ℝ≥0}
    (h : HasScalarScoreDensityCurve q a T)
    (r : ScalarLipschitzRepresentative a T lo hi K) :
    HasScalarScoreDensityCurve q r.coefficient T := by
  obtain ⟨hq,p,hp,hp0,C,hC,hps,heq⟩ := h
  refine ⟨hq,p,hp,hp0,C,hC,hps,?_⟩
  intro f hf hk t ht
  rw [r.generator_integral_eq (fun s=>(q s:Measure ℝ)) f t ht]
  exact heq f hf hk t ht

namespace OriginalLSVCoefficientValues

/-- The actual Euler path limit, its Brownian motion and original SDE now
carry the frozen-kernel identity, including for an all-time Lipschitz
representative constructed from H1. No solution curve, kernel identity,
pointwise-in-time Lipschitz assumption, or initial moment is supplied. -/
theorem scalarEuler_exists_ito_frozenDuhamel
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
      HasScalarFrozenDuhamelCurve (scalarPathMarginal d.T hT.le P) d.a d.T ∧
      (∀ f : ℝ →ᵇ ℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t t.property:Measure ℝ))
        (fun t=>∫ x,f x ∂(scalarPathMarginal d.T hT.le P t.1:Measure ℝ)) atTop) ∧
      ∃ L : ℝ≥0,∃ r : ScalarLipschitzRepresentative d.a d.T d.amin d.amax L,
        HasScalarScoreDensityCurve (scalarPathMarginal d.T hT.le P) r.coefficient d.T ∧
        HasScalarFrozenDuhamelCurve (scalarPathMarginal d.T hT.le P) r.coefficient d.T ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z=>(W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id := by
  obtain ⟨P,σ,hσ,hPlim,hP0,hcurve,hqn,W,hWB,hWM,hW2,hWQ,hIto⟩ :=
    d.scalarEuler_exists_identified_analytic_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  obtain ⟨L,⟨r⟩⟩ := original_scalar_exists_lipschitz_representative d.T d.amin d.amax K
    d.amin_pos d.amin_le_amax hK d.a D DD d.a_measurable hD hDD d.a_bounds hb hsec hc
  have hr := hcurve.lipschitzRepresentative r
  exact ⟨P,σ,hσ,hPlim,hP0,hcurve,
    hcurve.frozenDuhamel d.a_measurable d.amin d.amax d.amin_pos d.a_bounds,hqn,L,r,hr,
    hr.frozenDuhamel r.measurable d.amin d.amax d.amin_pos (fun s _ x=>r.bounds s x),
    W,hWB,hWM,hW2,hWQ,hIto⟩

end OriginalLSVCoefficientValues
end
end LSV
