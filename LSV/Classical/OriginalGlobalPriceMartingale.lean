import LSV.Classical.OriginalGlobalSDE
import LSV.Classical.OriginalWholeSpacePriceMartingale
import LSV.LocalMartingaleInitialShift

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section

theorem exponential_price_partialX :
    partialX (fun z : ℝ × ℝ => Real.exp z.1) = (fun z => Real.exp z.1) := by
  funext z
  unfold partialX
  rw [fderiv_exp (by fun_prop)]
  simp [fderiv_fst]

theorem exponential_price_partialY :
    partialY (fun z : ℝ × ℝ => Real.exp z.1) = (fun _ => 0) := by
  funext z
  unfold partialY
  rw [fderiv_exp (by fun_prop)]
  simp [fderiv_fst]

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C)

/-- The cancellation making the discounted exponential price harmonic
uses the original nonlinear variance in both drift and covariance. -/
theorem original_generator_exponential_price (w : ℝ × (ℝ × ℝ)) :
    (C.originalPathField H).generator (fun z => Real.exp z.1) w = 0 := by
  rw [PlanarCoefficientField.generator_formula]
  simp only [exponential_price_partialX, exponential_price_partialY]
  simp only [partialX, partialY, fderiv_const, ContinuousLinearMap.zero_apply]
  norm_num [originalPathField, generatorCoefficientVector]
  ring

theorem OriginalSDEPathLaw.price_local_martingale [Fact ((0 : ℝ) ≤ d.T)]
    (S : C.OriginalSDEPathLaw H)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ))) :
    let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := S.covarianceLaw.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t u => Real.exp (u t).1) μ := by
  let P := S.covarianceLaw
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P.pathLaw
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  have hi (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      Integrable ((C.originalPathField H).generator φ)
        ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P.pathLaw)
          (planarPathMarginal_continuous d.T hT.le P.pathLaw)) := by
    have he := P.occupation.trans C.occupation.symm
    rw [he]
    exact C.originalPathField_generator_integrable H φ hφ hc
  have hl := d.planar_smooth_generator_local_martingale_of_compact_tests hT
    (C.originalPathField H) P.pathLaw hi P.generator_martingales
      (fun z => Real.exp z.1) (by fun_prop)
  have hcomp : (C.originalPathField H).pathGeneratorCompensated
      (fun z => Real.exp z.1) d.T hT.le =
      (fun t u => Real.exp (u t).1 - Real.exp (u ⟨0, le_rfl, hT.le⟩).1) := by
    funext t u
    simp only [PlanarCoefficientField.pathGeneratorCompensated, planarPathCoefficientIntegral,
      C.original_generator_exponential_price H, integral_zero, sub_zero]
  rw [hcomp] at hl
  have hinit : Integrable (fun u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) =>
      Real.exp (u ⟨0, le_rfl, hT.le⟩).1) μ := by
    have hp : Integrable (fun z : ℝ × ℝ => Real.exp z.1)
        ((P.pathLaw.map (fun u => u ⟨0, le_rfl, hT.le⟩)) : Measure (ℝ × ℝ)) := by
      rw [P.initial]
      exact hi₀
    exact (integrable_map_measure (by fun_prop : Measurable (fun z : ℝ × ℝ => Real.exp z.1)).aestronglyMeasurable
      (ContinuousMap.measurable_eval _).aemeasurable).mp hp
  have ha : StronglyMeasurable[ℱ ⊥]
      (fun u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) => Real.exp (u ⟨0, le_rfl, hT.le⟩).1) :=
    Real.continuous_exp.comp_stronglyMeasurable (S.stateAdapted ⊥).fst
  have hh := local_martingale_add_initial μ ℱ _ hl _ ha hinit
  convert hh using 1
  funext t u
  exact (sub_add_cancel _ _).symm

/-- The local price martingale and its constant expectation are both now
derived for the same constructed SDE. Only the initial first price moment
is needed; in particular, deterministic initial states satisfy this. -/
theorem OriginalSDEPathLaw.price_martingale [Fact ((0 : ℝ) ≤ d.T)]
    (S : C.OriginalSDEPathLaw H)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x)))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ))) :
    Martingale (fun t (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) => Real.exp (u t).1)
      (relativeCompletedFiltration (S.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
        (planarNaturalPathFiltration d.T)) (S.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)) := by
  apply C.price_martingale K hK D DD hDm hDDm hb hsec hc hi₀
    (S.covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)) _
    (fun t u => u t) S.stateAdapted _ (OriginalSDEPathLaw.price_local_martingale C H S hi₀)
  intro t
  have hh := S.covarianceLaw.marginals t
  rw [planarPathMarginal_of_mem] at hh
  exact congrArg (fun ν : ProbabilityMeasure (ℝ × ℝ) => (ν : Measure (ℝ × ℝ))) hh

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
