import LSV.Classical.WholeSpaceGaussianLawEquation
import Mathlib.Probability.Kernel.Composition.WithDensity
import LSV.DominatedOccupationExitBudget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The occupation of the actual Gaussian probability curve has exactly
the smoothed space-time density. -/
theorem timeGaussianLaw_occupation (ε : ℝ) (hε : 0<ε) :
    (compactTimeMeasure d.T)⊗ₘnarrowContinuousKernel (C.timeGaussianLaw ε)
      (C.timeGaussianLaw_continuous ε)=
        ((compactTimeMeasure d.T).prod volume).withDensity
          (fun w=>ENNReal.ofReal (C.timeGaussianDensity ε w)) := by
  let κ := (Kernel.const ℝ (volume:Measure (ℝ×ℝ))).withDensity
    (fun t z=>ENNReal.ofReal (C.timeGaussianDensity ε (t,z)))
  have hm : Measurable (Function.uncurry
      (fun t z=>ENNReal.ofReal (C.timeGaussianDensity ε (t,z)))) :=
    (C.timeGaussianDensity_measurable ε).ennreal_ofReal
  letI : IsSFiniteKernel κ:=Kernel.IsSFiniteKernel.withDensity _
    (fun _ _=>ENNReal.ofReal_ne_top)
  have he : narrowContinuousKernel (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)=ᵐ[compactTimeMeasure d.T] κ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change (C.timeGaussianLaw ε t:Measure (ℝ×ℝ))=κ t
    rw [show κ t=volume.withDensity (fun z=>ENNReal.ofReal (C.timeGaussianDensity ε (t,z))) from
      Kernel.withDensity_apply _ hm t]
    exact C.timeGaussianLaw_density ε hε t ht.1
  rw [Measure.compProd_congr he]
  dsimp only [κ]
  rw [Measure.compProd_withDensity hm,Measure.compProd_const]

theorem timeGaussianCoefficient_integrable_occupation (ε : ℝ) (hε : 0<ε)
    (f : ℝ×(ℝ×ℝ)→ℝ)
    (hi : Integrable (fun w=>f w*C.timeGaussianDensity ε w)
      ((compactTimeMeasure d.T).prod volume)) :
    Integrable f ((compactTimeMeasure d.T)⊗ₘnarrowContinuousKernel
      (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)) := by
  rw [C.timeGaussianLaw_occupation ε hε,
    integrable_withDensity_iff (C.timeGaussianDensity_measurable ε).ennreal_ofReal
      (ae_of_all _ (fun w=>ENNReal.ofReal_lt_top))]
  apply hi.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with w hw
  rw [ENNReal.toReal_ofReal (C.timeGaussianDensity_positive ε hε w hw.1).le]

/-- All four averaged original coefficients retain their true occupation
integrability. The proof uses their actual fluxes, not local boundedness. -/
theorem timeGaussianAverages_integrable_occupation
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0<ε) (i : Fin 4) :
    Integrable (C.timeGaussianCoefficient ε (C.generatorCoefficientVector i))
      ((compactTimeMeasure d.T)⊗ₘnarrowContinuousKernel
        (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)) := by
  apply C.timeGaussianCoefficient_integrable_occupation ε hε
  apply (C.timeGaussianFluxVector_integrable_norm_le H ε hε i).1.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with w hw
  exact C.timeGaussianFluxVector_eq_density ε hε i w hw.1

/-- Five entries in the ordering x,y,xx,xy,yy used by the exit estimate.
The heat correction appears in the covariance and not in the drift. -/
def timeGaussianGeneratorVector (ε : ℝ) : Fin 5→ℝ×(ℝ×ℝ)→ℝ :=
  ![C.timeGaussianDrift ε 0,C.timeGaussianDrift ε 1,
    fun w=>C.timeGaussianCovariance ε 0 w/2,C.timeGaussianCovariance ε 1,
    fun w=>C.timeGaussianCovariance ε 2 w/2]

theorem timeGaussianGeneratorVector_integrable
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0<ε) (i : Fin 5) :
    Integrable (C.timeGaussianGeneratorVector ε i)
      ((compactTimeMeasure d.T)⊗ₘnarrowContinuousKernel
        (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)) := by
  have h0:=C.timeGaussianAverages_integrable_occupation H ε hε 0
  have h1:=C.timeGaussianAverages_integrable_occupation H ε hε 1
  have h2:=C.timeGaussianAverages_integrable_occupation H ε hε 2
  have h3:=C.timeGaussianAverages_integrable_occupation H ε hε 3
  fin_cases i
  · exact h0.neg.div_const 2
  · exact h3
  · exact (h0.add (integrable_const ε)).div_const 2
  · exact h1
  · exact (h2.add (integrable_const ε)).div_const 2

theorem timeGaussianGeneratorVector_generator (ε : ℝ) (φ : ℝ×ℝ→ℝ)
    (w : ℝ×(ℝ×ℝ)) :
    spatialLinearGenerator (C.timeGaussianGeneratorVector ε) φ w=
      C.timeGaussianGenerator ε φ w := by
  simp only [spatialLinearGenerator,timeGaussianGeneratorVector,spatialDifferentialJet,
    spatialTestJet,timeGaussianGenerator,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue,add_zero]
  ring

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
