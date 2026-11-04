import LSV.CommonMarginalWeightedConvergence
import LSV.ShiftedWeightedDerivativeStrongLimit

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Preserve the original centered Fisher budget for a calibrated flux with
common marginal. The scalar shift is allowed to be unbounded; its convergence
is deduced from calibration and strong L1, not assumed. No conditional moment
at twice the exponent is used. The resulting D is a genuine weak derivative
of the same limiting flux F. Applying this to the joint density P still
requires its own weak product/quotient argument or W1r closure. -/
theorem common_marginal_centered_derivative_of_strong_limit
    (Fn Dn : ℕ → X×Y → ℝ) (F : X×Y → ℝ) (q S : X → ℝ)
    (test div : T →ₗ[ℝ] (X×Y → ℝ))
    (hFn : ∀ n, Integrable (Fn n) (μ.prod ν))
    (hDn : ∀ n, Integrable (Dn n) (μ.prod ν))
    (hF : Integrable F (μ.prod ν))
    (hFn0 : ∀ n, ∀ᵐ z ∂μ.prod ν, 0 ≤ Fn n z)
    (hF0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ F z)
    (hmn : ∀ n, ∀ᵐ x ∂μ, (∫ y, Fn n (x,y) ∂ν) = q x)
    (hmarg : ∀ᵐ x ∂μ, (∫ y, F (x,y) ∂ν) = q x)
    (hS : AEStronglyMeasurable S μ)
    (hqS : Integrable (fun x => q x*S x) μ)
    (hzero : ∀ n, ∀ᵐ z ∂μ.prod ν, Fn n z = 0 → Dn n z = 0)
    (henergy : ∀ n, Integrable (fun z => (Dn n z-S z.1*Fn n z)^2/Fn n z) (μ.prod ν))
    (B : ℝ) (hB : ∀ᶠ n in atTop, (∫ z, (Dn n z-S z.1*Fn n z)^2/Fn n z ∂μ.prod ν) ≤ B)
    (hmeas : ∀ φ, AEStronglyMeasurable (test φ) (μ.prod ν))
    (hdmeas : ∀ φ, AEStronglyMeasurable (div φ) (μ.prod ν))
    (hbt : ∀ φ, ∃ C, ∀ᵐ z ∂μ.prod ν, |test φ z| ≤ C)
    (hbd : ∀ φ, ∃ C, ∀ᵐ z ∂μ.prod ν, |div φ z| ≤ C)
    (hweak : ∀ φ, ∀ᶠ n in atTop, (∫ z, Dn n z*test φ z ∂μ.prod ν) =
      -(∫ z, Fn n z*div φ z ∂μ.prod ν))
    (hlim : Tendsto (fun n => ∫ z, |Fn n z-F z| ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ D : X×Y → ℝ, Integrable D (μ.prod ν) ∧
      Integrable (fun z => (D z-S z.1*F z)^2/F z) (μ.prod ν) ∧
      (∀ φ, (∫ z, D z*test φ z ∂μ.prod ν) = -(∫ z, F z*div φ z ∂μ.prod ν)) ∧
      (∀ z, F z = 0 → D z = 0) ∧
      (∫ z, (D z-S z.1*F z)^2/F z ∂μ.prod ν) ≤ B := by
  obtain ⟨hbn,hb,hblim⟩ := common_marginal_weighted_L1 Fn F q S hFn hF hFn0 hF0
    hmn hmarg hS hqS hlim
  obtain ⟨D,hDi,hEi,hw,hz,he⟩ := shifted_weighted_derivative_of_strong_limit
    Fn (fun n z => S z.1*Fn n z) Fn Dn F (fun z => S z.1*F z) F test div
    hFn hbn hFn hDn hF hb hF hF0 hFn0
    (fun n => (hzero n).mono (fun z hz he => by simp [he,hz he]))
    henergy B hB hmeas hdmeas hbt hbd hweak hlim hblim hlim
  refine ⟨D,hDi,hEi,hw,?_,he⟩
  intro z hzero
  simpa only [hzero,mul_zero,sub_zero] using hz z hzero

end
end LSV
