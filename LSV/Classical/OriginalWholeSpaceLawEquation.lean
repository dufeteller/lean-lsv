import LSV.Classical.OriginalWholeSpaceMomentEvolution
import LSV.Classical.OriginalWholeSpaceCovariance

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The original nonlinear LSV generator, with the completed true conditional
moment and the original coefficients. -/
def wholeSpaceGenerator (d : OriginalLSVCoefficientValues) (p : ℝ×(ℝ×ℝ)→ℝ)
    (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.wholeSpaceEffectiveVariance p w*(partialX (partialX φ) w.2-partialX φ w.2)/2+
  d.wholeSpaceMixedCovariance p w*partialY (partialX φ) w.2+
  d.eta (w.1,w.2.2)^2*partialY (partialY φ) w.2/2+
  d.b (w.1,w.2.2)*partialY φ w.2

namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C)
include H

theorem generatorKernel_eq_density (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ))
    (ht : w.1∈Icc 0 d.T) :
    d.wholeSpaceWeakGeneratorKernel C.density (fun _=>1) φ w=
      C.density w*d.wholeSpaceGenerator C.density φ w := by
  unfold wholeSpaceWeakGeneratorKernel generatorTestWeights wholeSpaceGeneratorFluxVector
  simp only [Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero,one_mul]
  rw [d.wholeSpacePriceFlux_eq_density,C.mixedFlux_eq_density H w ht]
  unfold wholeSpaceGenerator
  ring

/-- The source in the integrated PDE equals the genuine generator integrated
against the same law, on one common a.e. set of time slices. -/
theorem generatorMoment_eq_law (φ : ℝ×ℝ→ℝ) :
    C.generatorMoment φ=ᵐ[compactTimeMeasure d.T]
      (fun t=>∫ z,d.wholeSpaceGenerator C.density φ (t,z) ∂(C.law t : Measure (ℝ×ℝ))) := by
  filter_upwards [C.density_slices,ae_restrict_mem measurableSet_Icc] with t hrep ht
  rw [hrep]
  have hpm : Measurable (fun z : ℝ×ℝ=>C.density (t,z)):=
    C.measurable.comp (measurable_const.prodMk measurable_id)
  rw [integral_withDensity_ofReal volume (fun z=>C.density (t,z)) hpm.aemeasurable
    (ae_of_all _ (fun z=>C.nonnegative (t,z)))]
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>C.generatorKernel_eq_density H φ (t,z) ht)

theorem lawGenerator_integrable (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun t=>∫ z,d.wholeSpaceGenerator C.density φ (t,z)
      ∂(C.law t : Measure (ℝ×ℝ))) (compactTimeMeasure d.T) :=
  (C.generatorMoment_integrable H φ hφ hc).congr (C.generatorMoment_eq_law H φ)

/-- The same continuous probability curve solves the original nonlinear
Fokker--Planck equation at EVERY time, with its true initial law. -/
theorem law_equation (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∫ z,φ z ∂(C.law t : Measure (ℝ×ℝ)))=
      (∫ z,φ z ∂(μ₀ : Measure (ℝ×ℝ)))+
      ∫ s in 0..t,∫ z,d.wholeSpaceGenerator C.density φ (s,z)
        ∂(C.law s : Measure (ℝ×ℝ)) := by
  have he:=C.lawMoment_initial_evolution H φ hφ hc t ht
  have hs : volume.restrict (Ioc 0 t)≤compactTimeMeasure d.T:=by
    change volume.restrict (Ioc 0 t)≤volume.restrict (Icc 0 d.T)
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le,hs.2.trans ht.2⟩
  have heq : (∫ s in 0..t,C.generatorMoment φ s)=
      ∫ s in 0..t,∫ z,d.wholeSpaceGenerator C.density φ (s,z)
        ∂(C.law s : Measure (ℝ×ℝ)) := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae ((C.generatorMoment_eq_law H φ).filter_mono (ae_mono hs))
  rw [heq] at he
  linarith

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
