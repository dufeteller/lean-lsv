import LSV.SpatialGaussianNarrowApproximation
import LSV.Classical.WholeSpaceTimeGaussianRegularization
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
attribute [local irreducible] spatialGaussianSmoothedLaw
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The real regularised law, including variance zero. At positive ε and
nonnegative t its density is exactly the previously constructed p_ε. -/
def timeGaussianLaw (ε t : ℝ) : ProbabilityMeasure (ℝ×ℝ) :=
  spatialGaussianSmoothedLaw (C.law t) (ε*(1+t))

theorem timeGaussianLaw_density (ε : ℝ) (hε : 0<ε) (t : ℝ) (ht : 0≤t) :
    (C.timeGaussianLaw ε t : Measure (ℝ×ℝ))=
      volume.withDensity (fun z=>ENNReal.ofReal (C.timeGaussianDensity ε (t,z))) :=
  spatialGaussianSmoothedLaw_density (C.law t) (ε*(1+t)) (mul_pos hε (by linarith))

theorem timeGaussianLaw_joint_continuous :
    Continuous (fun w : ℝ×ℝ=>C.timeGaussianLaw w.1 w.2) :=
  spatialGaussianSmoothedCurve_joint_continuous C.law C.continuous

theorem timeGaussianLaw_continuous (ε : ℝ) : Continuous (C.timeGaussianLaw ε) :=
  C.timeGaussianLaw_joint_continuous.comp (continuous_const.prodMk continuous_id)

/-- The initial trace is precisely the convolution μ₀*N(0,ε I). -/
theorem timeGaussianLaw_initial (ε : ℝ) :
    C.timeGaussianLaw ε 0=spatialGaussianSmoothedLaw μ₀ ε := by
  simp only [timeGaussianLaw,C.initial,add_zero,mul_one]

theorem timeGaussianLaw_zero (t : ℝ) : C.timeGaussianLaw 0 t=C.law t := by
  simp only [timeGaussianLaw,zero_mul,spatialGaussianSmoothedLaw_zero]

/-- Uniform narrow convergence on the full time interval against every
bounded continuous test, without any moment of the original price. -/
theorem timeGaussianLaw_uniform_test_convergence (φ : (ℝ×ℝ) →ᵇ ℝ) :
    TendstoUniformly
      (fun ε (t : Icc (0:ℝ) d.T)=>∫z,φ z ∂(C.timeGaussianLaw ε t : Measure (ℝ×ℝ)))
      (fun t=>∫z,φ z ∂(C.law t : Measure (ℝ×ℝ))) (𝓝 0) :=
  spatialGaussianSmoothedCurve_uniform_test_convergence C.law C.continuous d.T φ

/-- The same explicit probabilities converge narrowly at each time. -/
theorem timeGaussianLaw_tendsto (t : ℝ) :
    Tendsto (fun ε=>C.timeGaussianLaw ε t) (𝓝 0) (𝓝 (C.law t)) := by
  have hc : Continuous (fun ε=>C.timeGaussianLaw ε t):=
    C.timeGaussianLaw_joint_continuous.comp (continuous_id.prodMk continuous_const)
  simpa only [C.timeGaussianLaw_zero] using hc.tendsto 0

/-- A whole bounded range of smoothing parameters and all times form a
compact family of probabilities. In particular uniform tightness is derived,
not postulated, and includes ε=0. -/
theorem timeGaussianLaw_compact_family (E : ℝ) :
    IsCompact ((fun w : ℝ×ℝ=>C.timeGaussianLaw w.1 w.2) ''
      (Icc 0 E ×ˢ Icc 0 d.T)) :=
  spatialGaussianSmoothedCurve_compact_family C.law C.continuous d.T E

theorem timeGaussianLaw_uniform_tightness (E : ℝ) :
    IsTightMeasureSet {μ : Measure (ℝ×ℝ) | ∃ε∈Icc 0 E,∃t∈Icc 0 d.T,
      μ=(C.timeGaussianLaw ε t : Measure (ℝ×ℝ))} :=
  spatialGaussianSmoothedCurve_uniform_tightness C.law C.continuous d.T E

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
