import LSV.ScalarEulerFrozenDuhamel
import LSV.ScalarScoreDensityParametrix
import LSV.GaussianSignedPicardGlobalBound
import LSV.ScalarSignedParametrixLocalPositivity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Point-initial specialization of the actual scalar construction. The
same Euler limit and Brownian solve the original SDE, while the actual
parametrix of a derived Borel representative represents every positive-time
law. Its Gaussian upper envelope and local lower bound are proved outputs.
This theorem does not assert global strict positivity. -/
theorem scalarEuler_exists_ito_dirac_parametrix
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) (x₀ : ℝ)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),∃ L : ℝ≥0,
      ∃ r : ScalarLipschitzRepresentative d.a d.T d.amin d.amax L,
      (scalarPathMarginal d.T hT.le P 0:Measure ℝ)=Measure.dirac x₀ ∧
      HasScalarScoreDensityCurve (scalarPathMarginal d.T hT.le P) d.a d.T ∧
      HasScalarParametrixDensityCurve (scalarPathMarginal d.T hT.le P) r.coefficient d.T x₀ ∧
      HasGaussianKernelBound (scalarSignedParametrix r.coefficient) d.T (4*d.amax) 1
        (scalarFrozenLeadingBudget d.amin d.amax d.T*
          gaussianTimeGlobalBudget (scalarFrozenDefectBudget d.amin d.amax d.T L) d.T) ∧
      (∀ t∈Ioc 0 d.T,t≤scalarSignedNearDiagonalTime d.amin d.amax d.T 1 L →
        ∀ y,|x₀-y|≤Real.sqrt t →
          scalarFrozenNearDiagonalConstant d.amin d.amax d.T 1/(2*Real.sqrt t)≤
            scalarSignedParametrix r.coefficient ((0,t),(x₀,y))) ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        Martingale W (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        (∀ t,MemLp (W t) 2 (P:Measure _)) ∧
        Martingale (fun t z=>(W t z)^2-t.1) (scalarNaturalPathFiltration d.T) (P:Measure _) ∧
        d.IsScalarItoSolution hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W id := by
  let μ₀ : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac (x₀,0),by infer_instance⟩
  obtain ⟨P,σ,hσ,hPlim,hP0,hcurve,hDuh,hqn,L,r,hr,hrduh,W,hWB,hWM,hW2,hWQ,hIto⟩ :=
    d.scalarEuler_exists_ito_frozenDuhamel hT 0 le_rfl μ₀ D DD K hK hD hDD hb hsec hc
  have hi : (scalarPathMarginal d.T hT.le P 0:Measure ℝ)=Measure.dirac x₀ := by
    rw [hP0,ProbabilityMeasure.toMeasure_map]
    exact Measure.map_dirac' measurable_fst (x₀,0)
  have hupper := scalarSignedParametrix_global_gaussian_bound r.coefficient r.measurable
    d.amin d.amax d.T d.amin_pos (d.amin_pos.trans_le d.amin_le_amax)
    (fun s _ x=>r.bounds s x) L (fun s _=>r.lipschitz s)
  refine ⟨P,L,r,hi,hcurve,hr.signedParametrix r.measurable d.amin d.amax d.amin_pos
    (fun s _ x=>r.bounds s x) L (fun s _=>r.lipschitz s) x₀ hi,hupper,?_,
    W,hWB,hWM,hW2,hWQ,hIto⟩
  intro t ht hsmall y hxy
  simpa only [sub_zero,one_mul] using scalarSignedParametrix_near_diagonal_lower
    r.coefficient r.measurable d.amin d.amax d.T 1 d.amin_pos zero_le_one
    (fun s _ x=>r.bounds s x) L (fun s _=>r.lipschitz s)
    0 t x₀ y le_rfl ht.1 ht.2 (by simpa only [sub_zero] using hsmall)
    (by simpa only [sub_zero,one_mul] using hxy)

end OriginalLSVCoefficientValues
end
end LSV
