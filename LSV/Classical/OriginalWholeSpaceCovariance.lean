import LSV.Classical.WholeSpaceCovarianceIdentification

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def wholeSpaceEffectiveVariance (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.a (w.1,w.2.1)*Real.exp (d.ell w)/d.wholeSpaceConditionalMoment p (w.1,w.2.1)

def wholeSpaceMixedCovariance (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.rho w*d.eta (w.1,w.2.2)*Real.sqrt (d.wholeSpaceEffectiveVariance p w)

theorem wholeSpacePriceFlux_eq_density (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) :
    d.wholeSpacePriceFlux p w=d.wholeSpaceEffectiveVariance p w*p w := by
  unfold wholeSpacePriceFlux wholeSpaceCompletedFlux wholeSpaceEffectiveVariance
  ring

namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C)
include H

theorem effectiveVariance_positive (w : ℝ×(ℝ×ℝ)) (ht : w.1∈Icc 0 d.T) :
    0<d.wholeSpaceEffectiveVariance C.density w :=
  div_pos (mul_pos (d.amin_pos.trans_le (d.a_bounds w.1 ht w.2.1).1) (Real.exp_pos _))
    (H.core.conditional_positive _)

theorem effectiveVariance_measurable : Measurable (d.wholeSpaceEffectiveVariance C.density) :=
  ((d.a_measurable.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    d.ell_measurable.exp).div
      (H.core.conditional_measurable.comp (measurable_fst.prodMk measurable_snd.fst))

theorem mixedCovariance_measurable : Measurable (d.wholeSpaceMixedCovariance C.density) :=
  (d.rho_measurable.mul (d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd))).mul
    (C.effectiveVariance_measurable H).sqrt

/-- The strong mixed root-product limit is exactly the covariance times
the SAME density, including its zero set. -/
theorem mixedFlux_eq_density (w : ℝ×(ℝ×ℝ)) (ht : w.1∈Icc 0 d.T) :
    d.wholeSpaceMixedFlux C.density w=d.wholeSpaceMixedCovariance C.density w*C.density w := by
  have hid:=mixed_square_root_density_identity (d.a (w.1,w.2.1)) (Real.exp (d.ell w))
    (d.wholeSpaceConditionalMoment C.density (w.1,w.2.1)) (C.density w)
    (d.amin_pos.le.trans (d.a_bounds w.1 ht w.2.1).1) (Real.exp_pos _).le
    (H.core.conditional_positive _) (C.nonnegative w)
  unfold wholeSpaceMixedFlux wholeSpaceCompletedFlux wholeSpaceMixedCovariance
    wholeSpaceEffectiveVariance
  calc
    _=(d.rho w*d.eta (w.1,w.2.2))*(Real.sqrt (d.a (w.1,w.2.1))*
      (Real.sqrt (Real.exp (d.ell w)*C.density w/
        d.wholeSpaceConditionalMoment C.density (w.1,w.2.1))*Real.sqrt (C.density w))) := by ring
    _=_ := by rw [hid]; ring

/-- Positive semidefiniteness of the actual reconstructed covariance.
The only correlation restriction is the original strict bound. -/
theorem covariance_quadratic_nonnegative (w : ℝ×(ℝ×ℝ)) (ht : w.1∈Icc 0 d.T)
    (u v : ℝ) :
    0≤d.wholeSpaceEffectiveVariance C.density w*u^2+
      2*d.wholeSpaceMixedCovariance C.density w*u*v+d.eta (w.1,w.2.2)^2*v^2 := by
  let A:=d.wholeSpaceEffectiveVariance C.density w
  let r:=d.rho w
  let e:=d.eta (w.1,w.2.2)
  have hA : 0≤A:=(C.effectiveVariance_positive H w ht).le
  have hr : |r|≤1:=(d.rho_bound w.1 ht w.2.1 w.2.2).trans d.rhoStar_lt_one.le
  have hr2 : 0≤1-r^2 := by
    obtain ⟨hlo,hhi⟩:=abs_le.mp hr
    nlinarith [mul_nonneg (show 0≤1-r by linarith) (show 0≤1+r by linarith)]
  have hs:=Real.sq_sqrt hA
  have heq : d.wholeSpaceEffectiveVariance C.density w*u^2+
      2*d.wholeSpaceMixedCovariance C.density w*u*v+d.eta (w.1,w.2.2)^2*v^2=
      (Real.sqrt A*u+r*e*v)^2+(1-r^2)*(e*v)^2 := by
    change A*u^2+2*(r*e*Real.sqrt A)*u*v+e^2*v^2=_
    nlinarith [sq_nonneg (Real.sqrt A*u+r*e*v)]
  rw [heq]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hr2 (sq_nonneg _))

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
