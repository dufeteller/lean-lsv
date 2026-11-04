import LSV.PeriodicConvolutionSymmetry

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Joint continuity suffices for Fubini on two actual compact rectangles. -/
theorem continuous_double_rectangle_integrable (Lx Ly : ℝ)
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Integrable F ((rectangleMeasure Lx Ly).prod (rectangleMeasure Lx Ly)) := by
  apply (integrable_prod_iff hF.measurable.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun z => continuous_rect_integrable Lx Ly
      (fun x y => F (z,(x,y))) (hF.comp (continuous_const.prodMk continuous_id)))
  · have hc := rectIntegral_parameter_continuous Lx Ly
      (fun z u => ‖F (z,u)‖) hF.norm
    have hi := continuous_rect_integrable Lx Ly (fun x y =>
      rectIntegral Lx Ly (fun u v => ‖F ((x,y),(u,v))‖)) hc
    apply hi.congr
    exact ae_of_all _ (fun z => rectIntegral_eq_product_integral Lx Ly _
      (hF.norm.comp (continuous_const.prodMk continuous_id)))

/-- Interchanging complete spatial rectangles, with integrability derived
from continuity rather than imposed as an additional density hypothesis. -/
theorem rectIntegral_double_swap (Lx Ly : ℝ)
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    rectIntegral Lx Ly (fun x y => rectIntegral Lx Ly (fun u v => F ((x,y),(u,v))))=
    rectIntegral Lx Ly (fun u v => rectIntegral Lx Ly (fun x y => F ((x,y),(u,v)))) := by
  have hleft := rectIntegral_parameter_continuous Lx Ly (fun z u => F (z,u)) hF
  have hright := rectIntegral_parameter_continuous Lx Ly (fun u z => F (z,u))
    (hF.comp (continuous_snd.prodMk continuous_fst))
  have hl : rectIntegral Lx Ly (fun x y => rectIntegral Lx Ly (fun u v => F ((x,y),(u,v))))=
      ∫ z, ∫ u, F (z,u) ∂rectangleMeasure Lx Ly ∂rectangleMeasure Lx Ly := by
    rw [rectIntegral_eq_product_integral Lx Ly _ hleft]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => rectIntegral_eq_product_integral Lx Ly _
      (hF.comp (continuous_const.prodMk continuous_id)))
  have hr : rectIntegral Lx Ly (fun u v => rectIntegral Lx Ly (fun x y => F ((x,y),(u,v))))=
      ∫ u, ∫ z, F (z,u) ∂rectangleMeasure Lx Ly ∂rectangleMeasure Lx Ly := by
    rw [rectIntegral_eq_product_integral Lx Ly _ hright]
    apply integral_congr_ae
    exact ae_of_all _ (fun u => rectIntegral_eq_product_integral Lx Ly _
      (hF.comp (continuous_id.prodMk continuous_const)))
  rw [hl,hr]
  exact integral_integral_swap (continuous_double_rectangle_integrable Lx Ly F hF)
end
end LSV
