import LSV.ScalarResolventPotential
import LSV.ScalarSmoothTestSeparation

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarResolventPotentialBCF (μ : ProbabilityMeasure ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (scalarResolventPotential μ)
    (scalarResolventPotential_continuous μ) (1/2) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventPotential_bounds μ x).1]
      exact (scalarResolventPotential_bounds μ x).2)

/-- The double-kernel pairing equals integration of the actual potential.
Fubini is justified by boundedness under the product probability. -/
theorem scalarResolventPairing_eq_potential (μ ν : ProbabilityMeasure ℝ) :
    scalarResolventPairing μ ν =
      ∫ x, scalarResolventPotential ν x ∂(μ : Measure ℝ) := by
  exact integral_prod scalarResolventPairKernel
    (scalarResolventPairKernel.integrable (μ.prod ν : Measure (ℝ × ℝ)))

/-- This identity connects the kernel-defined energy, whose initial trace
is already controlled, with the potentials used in the PDE argument. -/
theorem scalarResolventEnergy_eq_potential_difference (μ ν : ProbabilityMeasure ℝ) :
    scalarResolventEnergy μ ν =
      (∫ x, (scalarResolventPotential μ x - scalarResolventPotential ν x) ∂(μ : Measure ℝ)) -
      (∫ x, (scalarResolventPotential μ x - scalarResolventPotential ν x) ∂(ν : Measure ℝ)) := by
  unfold scalarResolventEnergy
  simp_rw [scalarResolventPairing_eq_potential]
  have huu : Integrable (scalarResolventPotential μ) (μ : Measure ℝ) :=
    (scalarResolventPotentialBCF μ).integrable (μ : Measure ℝ)
  have huv : Integrable (scalarResolventPotential ν) (μ : Measure ℝ) :=
    (scalarResolventPotentialBCF ν).integrable (μ : Measure ℝ)
  have hvu : Integrable (scalarResolventPotential μ) (ν : Measure ℝ) :=
    (scalarResolventPotentialBCF μ).integrable (ν : Measure ℝ)
  have hvv : Integrable (scalarResolventPotential ν) (ν : Measure ℝ) :=
    (scalarResolventPotentialBCF ν).integrable (ν : Measure ℝ)
  rw [integral_sub huu huv, integral_sub hvu hvv]
  ring

/-- Equality of the resolvent potentials determines the original measures.
This uses the proved Green identity and separation by smooth compact tests,
and imposes no moment or density assumptions on either law. -/
theorem scalarResolventPotential_eq_ae_imp_eq (μ ν : ProbabilityMeasure ℝ)
    (h : scalarResolventPotential μ =ᵐ[volume] scalarResolventPotential ν) : μ = ν := by
  apply scalar_probability_eq_of_smooth_compact_moments μ ν
  intro f
  rw [← scalarResolventPotential_green μ f.1 f.2.1 f.2.2,
    ← scalarResolventPotential_green ν f.1 f.2.1 f.2.2]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem scalarResolventPotential_injective : Function.Injective scalarResolventPotential := by
  intro μ ν h
  apply scalarResolventPotential_eq_ae_imp_eq μ ν
  exact Filter.Eventually.of_forall (congrFun h)

end
end LSV
