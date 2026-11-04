import LSV.FiniteCenteredPriceDerivative

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace TorusLSVData

theorem smooth_centeredPriceShift (d : TorusLSVData) : ContDiff ℝ ∞ d.centeredPriceShift :=
  ((d.smooth_S.comp contDiff_fst).add d.smooth_ellX).sub (d.smooth_n.comp contDiff_fst)

/-- The price dual of the ACTUAL centered dissipation follows from its
actual calibrated derivative identity and periodic IBP. It is not an assumed
finite-energy statement about a limit. -/
theorem centered_price_dissipation_dual_bound (d : TorusLSVData)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpψ : PeriodicXY ψ d.Lx d.Ly) :
    -2*(∫ z, d.calibratedDensity z*(partialX ψ z+d.centeredPriceShift z*ψ z)
      ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.calibratedDensity z/d.a z.1)*(ψ z)^2 ∂rectangleMeasure d.Lx d.Ly) ≤ d.dissipation := by
  let F := d.calibratedDensity
  let R := d.centeredPriceShift
  have hF := d.smooth_calibratedDensity.continuous
  have hFx := (smooth_partialX _ d.smooth_calibratedDensity).continuous
  have hR := d.smooth_centeredPriceShift.continuous
  have hC : Continuous (fun z => partialX F z-R z*F z) := hFx.sub (hR.mul hF)
  have hc : Continuous (fun z => F z/d.a z.1) :=
    hF.div (d.sa.continuous.comp continuous_fst) (fun z => ne_of_gt (d.pa z.1))
  have hIBP := smooth_rect_ibp_x d.Lx d.Ly d.hLx F ψ
    d.smooth_calibratedDensity hψ d.per_calibratedDensity hpψ
  rw [rectIntegral_eq_product_integral _ _ (fun z => F z*partialX ψ z)
      (hF.mul (smooth_partialX _ hψ).continuous),
    rectIntegral_eq_product_integral _ _ (fun z => partialX F z*ψ z) (hFx.mul hψ.continuous)] at hIBP
  change (∫ z, F z*partialX ψ z ∂rectangleMeasure d.Lx d.Ly)=
    -(∫ z, partialX F z*ψ z ∂rectangleMeasure d.Lx d.Ly) at hIBP
  have h1 : Integrable (fun z => 2*((partialX F z-R z*F z)*ψ z)) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => 2*((partialX F (x,y)-R (x,y)*F (x,y))*ψ (x,y)))
      (continuous_const.mul (hC.mul hψ.continuous))
  have h2 : Integrable (fun z => (F z/d.a z.1)*(ψ z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => (F (x,y)/d.a x)*(ψ (x,y))^2) (hc.mul (hψ.continuous.pow 2))
  have h3c : Continuous (fun z => d.p z*((d.A z)^2+(d.B z)^2)) :=
    d.sp.continuous.mul ((d.smooth_A.continuous.pow 2).add (d.smooth_B.continuous.pow 2))
  have h3 : Integrable (fun z => d.p z*((d.A z)^2+(d.B z)^2)) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => d.p (x,y)*((d.A (x,y))^2+(d.B (x,y))^2)) h3c
  have hb := integral_mono (h1.sub h2) h3 (fun z => by
    have hh := fisher_dual_pointwise (F z/d.a z.1) (partialX F z-R z*F z) (ψ z)
      (div_pos (mul_pos (d.w_pos z) (d.pp z)) (d.pa z.1))
    rw [d.calibratedDensity_centered_energy] at hh
    change 2*((partialX F z-R z*F z)*ψ z)-(F z/d.a z.1)*(ψ z)^2≤d.p z*((d.A z)^2+(d.B z)^2)
    nlinarith [mul_nonneg (d.pp z).le (sq_nonneg (d.B z))])
  have he := rectIntegral_eq_product_integral d.Lx d.Ly (fun z => d.p z*((d.A z)^2+(d.B z)^2)) h3c
  change d.dissipation=∫ z, d.p z*((d.A z)^2+(d.B z)^2) ∂rectangleMeasure d.Lx d.Ly at he
  simp only [Pi.sub_apply] at hb
  erw [integral_sub h1 h2,integral_const_mul,← he] at hb
  have hFi : Integrable (fun z => F z*partialX ψ z) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => F (x,y)*partialX ψ (x,y)) (hF.mul (smooth_partialX _ hψ).continuous)
  have hDi : Integrable (fun z => partialX F z*ψ z) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => partialX F (x,y)*ψ (x,y)) (hFx.mul hψ.continuous)
  have hRi : Integrable (fun z => R z*F z*ψ z) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => R (x,y)*F (x,y)*ψ (x,y)) ((hR.mul hF).mul hψ.continuous)
  have hsplit : (∫ z, F z*(partialX ψ z+R z*ψ z) ∂rectangleMeasure d.Lx d.Ly)=
      (∫ z, F z*partialX ψ z ∂rectangleMeasure d.Lx d.Ly)+
        (∫ z, R z*F z*ψ z ∂rectangleMeasure d.Lx d.Ly) := by
    rw [← integral_add hFi hRi]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by dsimp only; ring)
  have hsplitD : (∫ z, (partialX F z-R z*F z)*ψ z ∂rectangleMeasure d.Lx d.Ly)=
      (∫ z, partialX F z*ψ z ∂rectangleMeasure d.Lx d.Ly)-
        (∫ z, R z*F z*ψ z ∂rectangleMeasure d.Lx d.Ly) := by
    rw [← integral_sub hDi hRi]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by dsimp only; ring)
  rw [hsplitD] at hb
  change -2*(∫ z, F z*(partialX ψ z+R z*ψ z) ∂rectangleMeasure d.Lx d.Ly)-_≤_
  rw [hsplit,hIBP]
  linarith
end TorusLSVData
end
end LSV
