import LSV.Classical.WholeSpaceGaussianRegularization
import LSV.SpatialGaussianVariableSmoothing

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

def timeGaussianDensity (ε : ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  C.gaussianDensity (ε*(1+w.1)) w

def timeGaussianCoefficient (ε : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  C.gaussianCoefficient (ε*(1+w.1)) f w

/-- Added heat covariance, but no added drift. The price drift of the
regularised linear equation is minus one half of component zero BEFORE
adding ε, as forced by convolution of the original weak equation. -/
def timeGaussianCovariance (ε : ℝ) : Fin 3→ℝ×(ℝ×ℝ)→ℝ :=
  ![fun w=>C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) w+ε,
    C.timeGaussianCoefficient ε (d.wholeSpaceMixedCovariance C.density),
    fun w=>C.timeGaussianCoefficient ε (fun u=>d.eta (u.1,u.2.2)^2) w+ε]

def timeGaussianDrift (ε : ℝ) : Fin 2→ℝ×(ℝ×ℝ)→ℝ :=
  ![fun w=>-C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) w/2,
    C.timeGaussianCoefficient ε (fun u=>d.b (u.1,u.2.2))]

theorem timeGaussianDensity_measurable (ε : ℝ) : Measurable (C.timeGaussianDensity ε) :=
  spatialGaussianLawWeight_variable_measurable C.law C.continuous
    (fun t=>ε*(1+t)) (by fun_prop) (fun _=>1) measurable_const

theorem timeGaussianCoefficient_measurable (ε : ℝ)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (C.timeGaussianCoefficient ε f) :=
  (spatialGaussianLawWeight_variable_measurable C.law C.continuous
    (fun t=>ε*(1+t)) (by fun_prop) f hf).div (C.timeGaussianDensity_measurable ε)

theorem timeGaussianDensity_positive (ε : ℝ) (hε : 0<ε)
    (w : ℝ×(ℝ×ℝ)) (ht : 0≤w.1) : 0<C.timeGaussianDensity ε w:=
  C.gaussianDensity_positive _ (mul_pos hε (by linarith)) w

theorem timeGaussianDensity_integrable_mass (ε : ℝ) (hε : 0<ε)
    (t : ℝ) (ht : 0≤t) :
    Integrable (fun z=>C.timeGaussianDensity ε (t,z)) volume ∧
      (∫z,C.timeGaussianDensity ε (t,z))=1:=
  C.gaussianDensity_integrable_mass (ε*(1+t)) (mul_pos hε (by linarith)) t

theorem timeGaussianCoefficient_flux (ε : ℝ) (hε : 0<ε)
    (f : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) (ht : 0≤w.1) :
    C.timeGaussianDensity ε w*C.timeGaussianCoefficient ε f w=
      spatialGaussianLawWeight (C.law w.1) (ε*(1+w.1)) (fun y=>f (w.1,y)) w.2:=
  C.gaussianCoefficient_flux _ (mul_pos hε (by linarith)) f w

/-- Ellipticity is derived from averaging the actual PSD covariance and
adding exactly the heat contribution. It is uniform in space, on one
common full-measure set of times, with lower bound ε. -/
theorem timeGaussianCovariance_elliptic (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐ t ∂compactTimeMeasure d.T,∀ z : ℝ×ℝ,∀ u v : ℝ,
      ε*(u^2+v^2)≤C.timeGaussianCovariance ε 0 (t,z)*u^2+
        2*C.timeGaussianCovariance ε 1 (t,z)*u*v+
        C.timeGaussianCovariance ε 2 (t,z)*v^2 := by
  filter_upwards [C.coefficients_integrable_slices H,ae_restrict_mem measurableSet_Icc]
    with t hi ht
  intro z u v
  have heps : 0<ε*(1+t):=mul_pos hε (by linarith [ht.1])
  have hh:=spatialGaussianConditionalCovariance_nonnegative (C.law t) _ heps
    (fun y=>d.wholeSpaceEffectiveVariance C.density (t,y))
    (fun y=>d.wholeSpaceMixedCovariance C.density (t,y))
    (fun y=>d.eta (t,y.2)^2) hi.1 hi.2.1 hi.2.2.1
    (ae_of_all _ (fun y u v=>C.covariance_quadratic_nonnegative H (t,y) ht u v)) z u v
  change 0≤C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) (t,z)*u^2+
    2*C.timeGaussianCoefficient ε (d.wholeSpaceMixedCovariance C.density) (t,z)*u*v+
    C.timeGaussianCoefficient ε (fun w=>d.eta (w.1,w.2.2)^2) (t,z)*v^2 at hh
  change ε*(u^2+v^2)≤
    (C.timeGaussianCoefficient ε (d.wholeSpaceEffectiveVariance C.density) (t,z)+ε)*u^2+
      2*C.timeGaussianCoefficient ε (d.wholeSpaceMixedCovariance C.density) (t,z)*u*v+
      (C.timeGaussianCoefficient ε (fun w=>d.eta (w.1,w.2.2)^2) (t,z)+ε)*v^2
  nlinarith only [hh]

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
