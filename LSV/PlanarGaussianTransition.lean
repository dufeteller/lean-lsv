import LSV.ScalarGaussianTransition
import Mathlib.Probability.Kernel.Composition.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Parameters of one planar Gaussian transition. These are auxiliary
discrete-step data, not extra hypotheses on the original LSV coefficients. -/
structure PlanarGaussianStep where
  meanX : ℝ × ℝ → ℝ
  meanY : ℝ × ℝ → ℝ
  lowerXX : ℝ × ℝ → ℝ
  lowerYX : ℝ × ℝ → ℝ
  lowerYY : ℝ × ℝ → ℝ
  meanX_measurable : Measurable meanX
  meanY_measurable : Measurable meanY
  lowerXX_measurable : Measurable lowerXX
  lowerYX_measurable : Measurable lowerYX
  lowerYY_measurable : Measurable lowerYY

def planarStandardGaussian : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

instance planarStandardGaussian_probability : IsProbabilityMeasure planarStandardGaussian := by
  unfold planarStandardGaussian
  infer_instance

namespace PlanarGaussianStep

def update (d : PlanarGaussianStep) (z g : ℝ × ℝ) : ℝ × ℝ :=
  (d.meanX z+d.lowerXX z*g.1,
    d.meanY z+d.lowerYX z*g.1+d.lowerYY z*g.2)

theorem update_measurable (d : PlanarGaussianStep) :
    Measurable (fun zg : (ℝ × ℝ) × (ℝ × ℝ) => d.update zg.1 zg.2) := by
  have h1:=d.meanX_measurable
  have h2:=d.meanY_measurable
  have h3:=d.lowerXX_measurable
  have h4:=d.lowerYX_measurable
  have h5:=d.lowerYY_measurable
  unfold update
  fun_prop

theorem update_measurable_right (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    Measurable (d.update z) := by
  unfold update
  fun_prop

/-- Pushforward of two independent standard Gaussian innovations. The
dependence on the current state is Borel and may be unbounded. -/
def kernel (d : PlanarGaussianStep) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  ((Kernel.deterministic (fun z : ℝ × ℝ => z) measurable_id).prod
    (Kernel.const (ℝ × ℝ) planarStandardGaussian)).map
      (fun zg => d.update zg.1 zg.2)

instance kernel_markov (d : PlanarGaussianStep) : IsMarkovKernel d.kernel := by
  exact Kernel.IsMarkovKernel.map _ d.update_measurable

theorem kernel_apply (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    d.kernel z=planarStandardGaussian.map (d.update z) := by
  rw [kernel,Kernel.map_apply _ d.update_measurable,Kernel.prod_apply,
    Kernel.deterministic_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map d.update_measurable measurable_prodMk_left]
  rfl

/-- Integration against the actual transition reduces to integration of
the explicit update against the fixed innovation law. -/
theorem integral_kernel (d : PlanarGaussianStep) (z : ℝ × ℝ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    (∫ y,f y ∂d.kernel z)=∫ g,f (d.update z g) ∂planarStandardGaussian := by
  rw [d.kernel_apply]
  exact integral_map (d.update_measurable_right z).aemeasurable hf.aestronglyMeasurable

theorem integrable_kernel_iff (d : PlanarGaussianStep) (z : ℝ × ℝ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    Integrable f (d.kernel z) ↔
      Integrable (fun g=>f (d.update z g)) planarStandardGaussian := by
  rw [d.kernel_apply]
  exact integrable_map_measure hf.aestronglyMeasurable
    (d.update_measurable_right z).aemeasurable

end PlanarGaussianStep
end
end LSV
