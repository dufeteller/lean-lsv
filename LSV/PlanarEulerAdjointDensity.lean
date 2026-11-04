import LSV.KernelMixtureDensity
import LSV.PlanarEulerKernelDensity
import LSV.AdjointPositiveDefectLocalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The explicit adjoint Euler density of an arbitrary finite source law. -/
def eulerAdjointDensity (d : PlanarCoefficientField) (t h : ℝ)
    (q : Measure (ℝ×ℝ)) (y : ℝ×ℝ) : ℝ :=
  ∫x,(d.eulerStep t h).density x y∂q

/-- The formula is a genuine measurable L1 density of the actual Euler
transport. The column integrability needed for Tonelli is derived from
finite mass; no moment of the source position is imposed. -/
theorem eulerAdjointDensity_spec (d : PlanarCoefficientField)
    (t h ε K : ℝ) (hh : 0<h) (hε : 0<ε)
    (hb : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (q : Measure (ℝ×ℝ)) [IsFiniteMeasure q] :
    Measurable (d.eulerAdjointDensity t h q) ∧
    (∀y,0≤d.eulerAdjointDensity t h q y) ∧
    Integrable (d.eulerAdjointDensity t h q) volume ∧
    (d.eulerStep t h).kernel∘ₘq=
      volume.withDensity (fun y=>ENNReal.ofReal (d.eulerAdjointDensity t h q y)) :=
  kernel_comp_real_mixture_density (d.eulerStep t h).kernel q volume
    (fun w=>(d.eulerStep t h).density w.1 w.2) (d.eulerStep t h).density_joint_measurable
    (fun w=>(d.eulerStep t h).density_nonnegative w.1 w.2)
    (fun x=>(d.eulerStep_kernel_density_of_bound t h ε K hh hε hb hell x).1)

/-- The actual positive Euler defect is bounded by the local L1 error of
the actual adjoint density. This reduction does not assert the vanishing
of that error. -/
theorem eulerStep_destination_defect_le_adjoint_L1 (d : PlanarCoefficientField)
    (t h ε K : ℝ) (hh : 0<h) (hε : 0<ε)
    (hb : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (q ν : Measure (ℝ×ℝ)) [IsFiniteMeasure q] [IsFiniteMeasure ν]
    (g : (ℝ×ℝ)→ℝ) (hg : Measurable g) (hg0 : ∀ᵐy∂volume,0≤g y)
    (hgi : Integrable g volume)
    (hν : ν=volume.withDensity (fun y=>ENNReal.ofReal (g y)))
    (D : Set (ℝ×ℝ)) (hD : MeasurableSet D) :
    (((d.eulerStep t h).kernel∘ₘq).restrict D-ν) univ≤
      ENNReal.ofReal (∫y in D,|d.eulerAdjointDensity t h q y-g y|) := by
  have hu:=d.eulerAdjointDensity_spec t h ε K hh hε hb hell q
  exact destination_positive_defect_le_density_L1 _ _ _ _ _ hu.1 hg hg0 hu.2.2.2 hν D hD
    (hu.2.2.1.sub hgi).integrableOn

end PlanarCoefficientField
end
end LSV
