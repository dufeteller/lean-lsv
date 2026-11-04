import LSV.Classical.SmoothFactorTimeProfile
import LSV.OriginalNonlinearScalarGrid

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Joint time regularity of the approximating coefficients is proved by
convolution. No time or forbidden spatial derivative of the original data
is added as a hypothesis. -/
theorem classicalScalarCurve_profile (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    (d.classicalScalarCurve hT n lam hlam μ₀).SmoothFactorTimeProfile := by
  have hV := (originalVarianceApproximation_two_sided_growth d.T d.ell
    d.ell_measurable d.ell_subquadratic).1 n
  have hEta := (originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos
    d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).1 n
  have hB := (originalDriftApproximation_properties d.T d.b d.b_measurable d.b_growth
    d.Cd d.Cd_nonneg d.b_one_sided).1 n
  let rho0 := extendedSpaceTimeCoefficient d.T d.rho
  have hrm : Measurable rho0 := extendedSpaceTimeCoefficient_measurable d.T d.rho d.rho_measurable
  have hrb : ∀ z, |rho0 z|≤d.rhoStar :=
    extendedSpaceTimeCoefficient_bounded d.T d.rho d.rhoStar d.rhoStar_nonneg d.rho_bound
  have hrg : CoefficientSubGaussianGrowth rho0 := by
    intro e he
    refine ⟨d.rhoStar,d.rhoStar_nonneg,?_⟩
    intro z
    exact (hrb z).trans (le_mul_of_one_le_right d.rhoStar_nonneg
      (Real.one_le_exp_iff.mpr (by positivity)))
  have hRho := periodicSpaceTimeCoefficient_smooth n rho0
    (coefficientGrowth_locallyIntegrable rho0 hrm hrg)
  have hshift : ContDiff ℝ ∞ (fun w : ℝ × (ℝ × ℝ) =>
      (w.1,(w.2.1-driftTorusRadius n,w.2.2-driftTorusRadius n))) :=
    contDiff_fst.prodMk ((contDiff_snd.fst.sub contDiff_const).prodMk
      (contDiff_snd.snd.sub contDiff_const))
  have hshift1 : ContDiff ℝ ∞ (fun w : ℝ × ℝ => (w.1,w.2-driftTorusRadius n)) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  refine ⟨?_,?_,?_,?_⟩
  · change ContDiff ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => (d.rectangleCoefficients n w.1).V w.2)
    have he : (fun w : ℝ × (ℝ × ℝ) => (d.rectangleCoefficients n w.1).V w.2)=
        (fun w => originalVarianceApproximation d.T n d.ell
          (w.1,(w.2.1-driftTorusRadius n,w.2.2-driftTorusRadius n))) := by
      funext w; rw [(d.rectangleCoefficients_identification n w.1).2.2.2.1]; rfl
    rw [he]; exact hV.comp hshift
  · change ContDiff ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => (d.rectangleCoefficients n w.1).rho w.2)
    have he : (fun w : ℝ × (ℝ × ℝ) => (d.rectangleCoefficients n w.1).rho w.2)=
        (fun w => originalCorrelationApproximation d.T n d.rho
          (w.1,(w.2.1-driftTorusRadius n,w.2.2-driftTorusRadius n))) := by
      funext w; rw [(d.rectangleCoefficients_identification n w.1).2.2.2.2]; rfl
    rw [he]; exact hRho.comp hshift
  · change ContDiff ℝ ∞ (fun w : ℝ × ℝ => (d.rectangleCoefficients n w.1).eta w.2)
    have he : (fun w : ℝ × ℝ => (d.rectangleCoefficients n w.1).eta w.2)=
        (fun w => originalDiffusionApproximation d.T d.etaMax n d.eta (w.1,w.2-driftTorusRadius n)) := by
      funext w; rw [(d.rectangleCoefficients_identification n w.1).2.1]; rfl
    rw [he]; exact hEta.comp hshift1
  · change ContDiff ℝ ∞ (fun w : ℝ × ℝ => (d.rectangleCoefficients n w.1).b w.2)
    have he : (fun w : ℝ × ℝ => (d.rectangleCoefficients n w.1).b w.2)=
        (fun w => originalDriftApproximation d.T n d.b (w.1,w.2-driftTorusRadius n)) := by
      funext w; rw [(d.rectangleCoefficients_identification n w.1).2.2.1]; rfl
    rw [he]; exact hB.comp hshift1

end OriginalLSVCoefficientValues
end
end LSV
