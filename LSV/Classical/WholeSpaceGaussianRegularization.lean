import LSV.Classical.WholeSpaceCoefficientOccupation
import LSV.SpatialGaussianCovarianceSmoothing

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

def gaussianDensity (ε : ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialGaussianLawDensity (C.law w.1) ε w.2

def gaussianCoefficient (ε : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialGaussianConditionalWeight (C.law w.1) ε (fun y=>f (w.1,y)) w.2

theorem gaussianDensity_positive (ε : ℝ) (hε : 0<ε) (w : ℝ×(ℝ×ℝ)) :
    0<C.gaussianDensity ε w:=spatialGaussianLawDensity_positive (C.law w.1) ε hε w.2

theorem gaussianDensity_measurable (ε : ℝ) : Measurable (C.gaussianDensity ε) :=
  spatialGaussianLawWeight_joint_measurable C.law C.continuous ε (fun _=>1) measurable_const

theorem gaussianDensity_integrable_mass (ε : ℝ) (hε : 0<ε) (t : ℝ) :
    Integrable (fun z=>C.gaussianDensity ε (t,z)) volume ∧
      (∫ z,C.gaussianDensity ε (t,z) ∂volume)=1:=
  spatialGaussianLawDensity_integrable_mass (C.law t) ε hε

theorem gaussianCoefficient_measurable (ε : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (C.gaussianCoefficient ε f) :=
  (spatialGaussianLawWeight_joint_measurable C.law C.continuous ε f hf).div
    (C.gaussianDensity_measurable ε)

theorem gaussianCoefficients_measurable (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) :
    Measurable (C.gaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density)) ∧
    Measurable (C.gaussianCoefficient ε (d.wholeSpaceMixedCovariance C.density)) ∧
    Measurable (C.gaussianCoefficient ε (fun w=>d.eta (w.1,w.2.2)^2)) ∧
    Measurable (C.gaussianCoefficient ε (fun w=>d.b (w.1,w.2.2))) :=
  ⟨C.gaussianCoefficient_measurable ε _ (C.effectiveVariance_measurable H),
    C.gaussianCoefficient_measurable ε _ (C.mixedCovariance_measurable H),
    C.gaussianCoefficient_measurable ε _
      ((d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2),
    C.gaussianCoefficient_measurable ε _
      (d.b_measurable.comp (measurable_fst.prodMk measurable_snd.snd))⟩

/-- Exact recovery of the genuinely convolved coefficient-law flux. -/
theorem gaussianCoefficient_flux (ε : ℝ) (hε : 0<ε) (f : ℝ×(ℝ×ℝ)→ℝ)
    (w : ℝ×(ℝ×ℝ)) :
    C.gaussianDensity ε w*C.gaussianCoefficient ε f w=
      spatialGaussianLawWeight (C.law w.1) ε (fun y=>f (w.1,y)) w.2 :=
  spatialGaussianConditionalWeight_flux (C.law w.1) ε hε _ w.2

/-- This is a CONSTRUCTED spatially regularised covariance from the same
Fokker--Planck curve. Its positivity is a conclusion, not an input. No law
on trajectories or superposition assertion is hidden in this result. -/
theorem gaussianCovariance_nonnegative (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐ t ∂compactTimeMeasure d.T,∀ z : ℝ×ℝ,∀ u v : ℝ,
      0≤C.gaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) (t,z)*u^2+
        2*C.gaussianCoefficient ε (d.wholeSpaceMixedCovariance C.density) (t,z)*u*v+
        C.gaussianCoefficient ε (fun w=>d.eta (w.1,w.2.2)^2) (t,z)*v^2 := by
  filter_upwards [C.coefficients_integrable_slices H,ae_restrict_mem measurableSet_Icc]
    with t hi ht
  intro z u v
  exact spatialGaussianConditionalCovariance_nonnegative (C.law t) ε hε
    (fun y=>d.wholeSpaceEffectiveVariance C.density (t,y))
    (fun y=>d.wholeSpaceMixedCovariance C.density (t,y))
    (fun y=>d.eta (t,y.2)^2) hi.1 hi.2.1 hi.2.2.1
    (ae_of_all _ (fun y u v=>C.covariance_quadratic_nonnegative H (t,y) ht u v)) z u v

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
