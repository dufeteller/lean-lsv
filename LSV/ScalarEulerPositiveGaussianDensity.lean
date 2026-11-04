import LSV.ScalarOriginalGaussianKernel
import LSV.GaussianInitialMixtureBounds
import LSV.ScalarEulerFrozenDuhamel

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- One Borel, everywhere positive density at each positive time, with
two-sided Gaussian-mixture bounds appropriate to any initial probability.
The density is the actual initial-law average of the one parametrix. -/
def HasPositiveGaussianMixtureCurve
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  Measurable (scalarParametrixInitialMixture a (q 0)) ∧
  (∀t∈Ioc 0 T,∀y,0<scalarParametrixInitialMixture a (q 0) (t,y)) ∧
  HasScalarMixedParametrixDensityCurve q a T ∧
  ∃c C B V : ℝ,0<c ∧ 0<C ∧ 0≤B ∧ 0<V ∧ ∀t∈Ioc 0 T,∀y,
    c/Real.sqrt t*(∫x,Real.exp (-C*|x-y|^2/t) ∂(q 0:Measure ℝ))≤
      scalarParametrixInitialMixture a (q 0) (t,y) ∧
    scalarParametrixInitialMixture a (q 0) (t,y)≤
      B*∫x,gaussianHeatKernel (V*t) (x-y) ∂(q 0:Measure ℝ)

/-- The kernel theorem and the independently proved law identification
supply all density conclusions; no moment of the initial law is used. -/
theorem HasPositiveGaussianScalarKernel.initialMixture
    {a : ℝ × ℝ → ℝ} {T : ℝ} (hkernel : HasPositiveGaussianScalarKernel a T)
    (ha : Measurable a) (q : ℝ → ProbabilityMeasure ℝ)
    (hmixture : HasScalarMixedParametrixDensityCurve q a T) :
    HasPositiveGaussianMixtureCurve q a T := by
  obtain ⟨hm,_,hlaws,_,c,C,B,V,hc,hC,hB,hV,hupper,hlower⟩ := hkernel
  refine ⟨scalarParametrixInitialMixture_measurable a ha (q 0),?_,hmixture,
    c,C,B,V,hc,hC,hB,hV,?_⟩
  · intro t ht y
    exact gaussianBoundedKernel_probability_integral_pos _ hm T V B hV hB hupper
      (q 0) 0 t y le_rfl ht.1 ht.2 (fun x=>(hlaws 0 t le_rfl ht.1 ht.2 x).2.2 y)
  · intro t ht y
    have hl := gaussianBoundedKernel_probability_integral_lower_mixture _ hm T V B hV hB hupper
      (q 0) 0 t y c C le_rfl ht.1 ht.2 hC.le (fun x=>hlower 0 t x y le_rfl ht.1 ht.2)
    have hu := gaussianBoundedKernel_probability_integral_abs_le_mixture _ hm T V B hV hB hupper
      (q 0) 0 t y le_rfl ht.1 ht.2
    refine ⟨?_,?_⟩
    · simpa only [sub_zero,scalarParametrixInitialMixture] using hl
    · exact (le_abs_self _).trans (by
        simpa only [sub_zero,scalarParametrixInitialMixture] using hu)

namespace OriginalLSVCoefficientValues

/-- Terminal scalar assembly from original H1 and an arbitrary initial
probability: the SAME path law and Brownian solve the original SDE, their
marginals solve the original FP equation, have the proved positive Gaussian
mixture density, and are the uniform-in-time weak limit of the WHOLE
recentered periodic family. No solution, density, kernel sign, transition
identity, Gaussian estimate, or initial moment is a premise. The separate
strong-existence and stability theorems apply under these same H1 inputs. -/
theorem scalarEuler_exists_positive_gaussian_density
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
      ∃ L : ℝ≥0,∃ rep : ScalarLipschitzRepresentative d.a d.T d.amin d.amax L,
        HasPositiveGaussianScalarKernel rep.coefficient d.T ∧
        HasPositiveGaussianMixtureCurve (scalarPathMarginal d.T hT.le P) rep.coefficient d.T ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z=>(W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id := by
  obtain ⟨P,σ,hσ,hPlim,hP0,hcurve,hDuh,hqn,L,rep,hr,_,W,hWB,hWM,hW2,hWQ,hIto⟩ :=
    d.scalarEuler_exists_ito_frozenDuhamel hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  have hk := d.scalar_representative_positive_gaussian_kernel D DD K hK hD hDD hb hsec hc L rep
  have hm := hr.signedParametrixMixture rep.measurable d.amin d.amax d.amin_pos
    (fun s _ x=>rep.bounds s x) L (fun s _=>rep.lipschitz s)
  exact ⟨P,σ,hσ,hPlim,hP0,hcurve,hDuh,hqn,L,rep,hk,hk.initialMixture rep.measurable _ hm,
    W,hWB,hWM,hW2,hWQ,hIto⟩

end OriginalLSVCoefficientValues
end
end LSV
