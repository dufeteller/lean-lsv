import LSV.Classical.OriginalGlobalPriceMartingale
import LSV.Classical.OriginalGlobalCalibration
import LSV.Classical.OriginalWholeSpaceProcessConditioning
import LSV.Classical.OriginalWholeSpaceRootRegularity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)}

/-- The final conclusions all refer to the same density, conditional
moment, path law and original stochastic integrals. The scalar target is
itself an actual solution of the prescribed scalar Ito equation. -/
def CalibratedSDEConclusions (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C) (S : C.OriginalSDEPathLaw H) : Prop :=
  WholeSpaceRootRegularity d.T C.density ∧
  Measurable (d.wholeSpaceConditionalMoment C.density) ∧
  (∀ tx, 0 < d.wholeSpaceConditionalMoment C.density tx) ∧
  (let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := S.covarianceLaw.pathLaw
   let Z := fun (t : ℝ) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) => u (scalarTimeClamp d.T hT.le t)
   ∀ᵐ t ∂compactTimeMeasure d.T,
     Integrable (fun u => Real.exp (d.ell (t, Z t u))) μ ∧
     Integrable (fun u => d.wholeSpaceConditionalMoment C.density (t, (Z t u).1)) μ ∧
     (fun u => d.wholeSpaceConditionalMoment C.density (t, (Z t u).1)) =ᵐ[μ]
       μ[fun u => Real.exp (d.ell (t, Z t u)) |
         MeasurableSpace.comap (fun u => (Z t u).1) inferInstance]) ∧
  Martingale (fun t (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) => Real.exp (u t).1)
    (relativeCompletedFiltration (S.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
      (planarNaturalPathFiltration d.T)) (S.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)) ∧
  ∃ Q : ProbabilityMeasure C(Icc (0 : ℝ) d.T, ℝ),
    ∃ W : Icc (0 : ℝ) d.T → C(Icc (0 : ℝ) d.T, ℝ) → ℝ,
      FiniteHorizonBrownian d.T hT.le (Q : Measure _) (scalarNaturalPathFiltration d.T) W ∧
      d.IsScalarItoSolution hT.le (Q : Measure _) (scalarNaturalPathFiltration d.T) W id ∧
      HasScalarScoreDensityCurve (scalarPathMarginal d.T hT.le Q) d.a d.T ∧
      ∀ t : Icc (0 : ℝ) d.T,
        (planarPathMarginal d.T hT.le S.covarianceLaw.pathLaw t.1).map Prod.fst =
          scalarPathMarginal d.T hT.le Q t.1

end WholeSpaceDensityCurve

/-- Calibrated weak existence with all conclusions assembled from the
original real-factor G0 hypotheses. The only price-moment assumption in
this general-initial-law version is its initial first exponential moment.
It is discharged automatically in the point-initial theorem below. -/
theorem original_calibrated_weak_existence
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hp₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃ H : WholeSpaceGeneratorFluxes C, ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S := by
  letI : Fact ((0 : ℝ) ≤ d.T) := ⟨hT.le⟩
  obtain ⟨C, H, ⟨S⟩⟩ := d.original_whole_space_sde hT lam hlam μ₀ hi₀
    h K hK D DD hDm hDDm hb hsec hc
  have hr := WholeSpaceDensityCurve.root_regular d hT lam hlam μ₀ hi₀ h K hK D DD
    hDm hDDm hb hsec C H.core
  have hcond := C.process_conditional_expectation hlam hi₀
    (S.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (fun t u => u (scalarTimeClamp d.T hT.le t))
    (fun _ => ContinuousMap.measurable_eval _) (by
      intro t ht
      have he : scalarTimeClamp d.T hT.le t = (⟨t, ht⟩ : Icc (0 : ℝ) d.T) :=
        Subtype.ext (scalarTimeClamp_value d.T hT.le t ht)
      rw [he]
      have hh := S.covarianceLaw.marginals ⟨t, ht⟩
      rw [planarPathMarginal_of_mem] at hh
      exact congrArg (fun ν : ProbabilityMeasure (ℝ × ℝ) => (ν : Measure (ℝ × ℝ))) hh)
  have hmart := WholeSpaceDensityCurve.OriginalSDEPathLaw.price_martingale C H S
    K hK D DD hDm hDDm hb hsec hc hp₀
  obtain ⟨Q, _, _, _, _, hscore, hqlim, W, hW, _, _, _, hIto⟩ :=
    d.scalarEuler_exists_identified_analytic_curve hT lam hlam.le μ₀ D DD K hK hDm hDDm hb hsec hc
  have hcal := C.price_marginal_of_scalar_limit _ hqlim
  refine ⟨C, H, S, hr, H.core.conditional_measurable, H.core.conditional_positive,
    hcond, hmart, Q, W, hW, hIto, hscore, ?_⟩
  intro t
  rw [S.covarianceLaw.marginals t]
  exact hcal t.1 t.2

/-- The book's deterministic initial condition needs no additional
initial-moment premise: both initial budgets are explicit finite values. -/
theorem original_calibrated_weak_existence_point
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (z₀ : ℝ × ℝ)
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x))) :
    ∃ C : d.WholeSpaceDensityCurve hT 1 (by norm_num)
        (⟨Measure.dirac z₀, by infer_instance⟩ : ProbabilityMeasure (ℝ × ℝ)),
      ∃ H : WholeSpaceGeneratorFluxes C, ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S := by
  exact d.original_calibrated_weak_existence hT 1 (by norm_num)
    ⟨Measure.dirac z₀, by infer_instance⟩
    (integrable_dirac (by simp)) (integrable_dirac (by simp))
    h K hK D DD hDm hDDm hb hsec hc

end OriginalLSVCoefficientValues
end
end LSV
