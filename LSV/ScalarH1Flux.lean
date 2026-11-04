import LSV.ScalarConstructedH1
import LSV.ScalarWeakProduct

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalar_periodic_square_product_integrable (T L : ℝ)
    (f a : ℝ × ℝ → ℝ)
    (hf : Integrable (fun tx => (f tx)^2) (activePriceMeasure T L))
    (ha : Continuous a) :
    Integrable (fun tx => (a tx*f tx)^2) (activePriceMeasure T L) := by
  have h := scalar_periodic_product_integrable T L (fun tx => (f tx)^2)
    (fun tx => (a tx)^2) hf (ha.pow 2)
  simpa only [mul_pow,mul_comm] using h

theorem integrable_square_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => (f x)^2) μ) (hg2 : Integrable (fun x => (g x)^2) μ) :
    Integrable (fun x => (f x+g x)^2) μ := by
  have h := ((memLp_two_iff_integrable_sq hf).mpr hf2).add
    ((memLp_two_iff_integrable_sq hg).mpr hg2)
  exact (memLp_two_iff_integrable_sq (hf.add hg)).mp h

namespace SmoothPeriodicScalarInput

/-- Both the density and its forward flux have square-integrable weak spatial
derivatives. The selected Q and the product rule concern the same actual q. -/
theorem weakDensity_and_flux_H1 (d : SmoothPeriodicScalarInput) :
    ∃ Q : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q ∧
      HasScalarPeriodicWeakDerivative d.T d.L (fun tx => d.a tx*d.weakDensity tx)
        (fun tx => d.a tx*Q tx+partialY d.a tx*d.weakDensity tx) ∧
      Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (d.a tx*d.weakDensity tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (d.a tx*Q tx+partialY d.a tx*d.weakDensity tx)^2)
        (activePriceMeasure d.T d.L) := by
  obtain ⟨Q,hq,hq2,hQ2⟩ := d.weakDensity_H1_regular
  have hd := (smooth_partialY d.a d.smooth_a).continuous
  refine ⟨Q,hq,scalar_periodic_weak_product d.T d.L _ Q d.a hq d.smooth_a d.periodic_a,
    hq2,hQ2,scalar_periodic_square_product_integrable _ _ _ _ hq2 d.smooth_a.continuous,?_⟩
  exact integrable_square_add (d.smooth_a.continuous.aestronglyMeasurable.mul hq.2.1.aestronglyMeasurable)
    (hd.aestronglyMeasurable.mul hq.1.aestronglyMeasurable)
    (scalar_periodic_square_product_integrable _ _ _ _ hQ2 d.smooth_a.continuous)
    (scalar_periodic_square_product_integrable _ _ _ _ hq2 hd)

end SmoothPeriodicScalarInput
end
end LSV
