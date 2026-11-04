import LSV.RootRegularization
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- On the actual smooth approximants the regularized weak chain identity
is derived from differentiation and integration by parts, not assumed.
This auxiliary result does not impose smoothness on the eventual weak limit. -/
theorem smooth_regularized_root_weak_identity
    (p : (ℝ × ℝ) → ℝ) (hp : ContDiff ℝ ∞ p) (hp0 : ∀ z, 0 ≤ p z)
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (v : ℝ × ℝ) (φ : smoothCompactTests) :
    (∫ z, regularizedRootGradient α ε (p z) (fderiv ℝ p z v)*φ z) =
      -(∫ z, regularizedRoot α ε (p z)*smoothTestDerivative v φ z) := by
  let f := fun z => regularizedRoot α ε (p z)
  let G := fun z => regularizedRootGradient α ε (p z) (fderiv ℝ p z v)
  have hfd (z : ℝ × ℝ) : DifferentiableAt ℝ f z :=
    (regularizedRoot_hasDerivAt α ε (p z) (hp0 z) hε).differentiableAt.comp z
      (hp.differentiable (by simp) z)
  have hfder (z : ℝ × ℝ) : fderiv ℝ f z v = G z := by
    have hh := (regularizedRoot_hasDerivAt α ε (p z) (hp0 z) hε).comp_hasFDerivAt z
      (hp.differentiable (by simp) z).hasFDerivAt
    have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) hh.fderiv
    simpa only [f, G, regularizedRootGradient, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_apply, Function.comp_def, smul_eq_mul,
      mul_comm, mul_left_comm, mul_assoc] using he
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hfd z).continuousAt)
  have hpv : ContDiff ℝ ∞ (fun z => fderiv ℝ p z v) :=
    (hp.fderiv_right (by simp)).clm_apply contDiff_const
  have hpc : Continuous (fun z => fderiv ℝ p z v) := hpv.continuous
  have hGc : Continuous G := by
    exact (((hp.continuous.add_const ε).rpow_const
      (fun z => Or.inl (ne_of_gt (by linarith [hp0 z] : 0 < p z+ε)))).const_mul α).mul hpc
  have hφd : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hφk : HasCompactSupport (smoothTestDerivative v φ) := φ.property.2.fderiv_apply ℝ v
  have hi1 : Integrable (fun z => fderiv ℝ f z v*φ z) volume := by
    have hi := (hGc.mul φ.property.1.continuous).integrable_of_hasCompactSupport (μ := volume)
      φ.property.2.mul_left
    convert hi using 1
    ext z
    simp only [Pi.mul_apply, hfder]
  have hi2 : Integrable (fun z => f z*fderiv ℝ (φ : (ℝ × ℝ) → ℝ) z v) volume :=
    (hfc.mul hφd.continuous).integrable_of_hasCompactSupport hφk.mul_left
  have hi3 : Integrable (fun z => f z*φ z) volume :=
    (hfc.mul φ.property.1.continuous).integrable_of_hasCompactSupport φ.property.2.mul_left
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun z _ => hfd z) (fun z _ => φ.property.1.differentiable (by simp) z)
  simp only [hfder] at hh
  change (∫ z, G z*φ z) = -(∫ z, f z*smoothTestDerivative v φ z)
  change (∫ z, f z*smoothTestDerivative v φ z) = -(∫ z, G z*φ z) at hh
  linarith
end
end LSV
