import LSV.FiniteCenteredPriceDual

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace TorusLSVData

theorem factor_component_dual_bound (d : TorusLSVData)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpψ : PeriodicXY ψ d.Lx d.Ly) :
    -2*(∫ z, d.p z*partialY ψ z ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.p z/(d.eta z.2)^2)*(ψ z)^2 ∂rectangleMeasure d.Lx d.Ly) ≤ (∫ z, d.p z*(d.B z)^2 ∂rectangleMeasure d.Lx d.Ly) := by
  have hD := (smooth_partialY _ d.sp).continuous
  have hη : Continuous (fun z : ℝ × ℝ => d.eta z.2) := d.seta.continuous.comp continuous_snd
  have hc : Continuous (fun z => d.p z/(d.eta z.2)^2) :=
    d.sp.continuous.div (hη.pow 2) (fun z => pow_ne_zero _ (ne_of_gt (d.peta z.2)))
  have hIBP := smooth_rect_ibp_y d.Lx d.Ly d.hLy d.p ψ d.sp hψ d.per_p hpψ
  rw [rectIntegral_eq_product_integral _ _ (fun z => d.p z*partialY ψ z)
    (d.sp.continuous.mul (smooth_partialY _ hψ).continuous),
    rectIntegral_eq_product_integral _ _ (fun z => partialY d.p z*ψ z) (hD.mul hψ.continuous)] at hIBP
  change (∫ z, d.p z*partialY ψ z ∂rectangleMeasure d.Lx d.Ly)=
    -(∫ z, partialY d.p z*ψ z ∂rectangleMeasure d.Lx d.Ly) at hIBP
  have h1 : Integrable (fun z => 2*(partialY d.p z*ψ z)) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => 2*(partialY d.p (x,y)*ψ (x,y)))
      (continuous_const.mul (hD.mul hψ.continuous))
  have h2 : Integrable (fun z => (d.p z/(d.eta z.2)^2)*(ψ z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => (d.p (x,y)/(d.eta y)^2)*(ψ (x,y))^2)
      (hc.mul (hψ.continuous.pow 2))
  have h3c : Continuous (fun z => d.p z*(d.B z)^2) :=
    d.sp.continuous.mul (d.smooth_B.continuous.pow 2)
  have h3 : Integrable (fun z => d.p z*(d.B z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable d.Lx d.Ly
    (fun x y => d.p (x,y)*(d.B (x,y))^2) h3c
  have hb := integral_mono (h1.sub h2) h3 (fun z => by
    have he : (partialY d.p z)^2/(d.p z/(d.eta z.2)^2)=d.p z*(d.B z)^2 := by
      rcases z with ⟨x,y⟩
      rw [TorusLSVData.B,d.g_formula]
      field_simp [ne_of_gt (d.pp (x,y)),ne_of_gt (d.peta y)]
      <;> ring
    have hh := fisher_dual_pointwise (d.p z/(d.eta z.2)^2) (partialY d.p z) (ψ z)
      (div_pos (d.pp z) (sq_pos_of_pos (d.peta z.2)))
    rw [he] at hh
    change 2*(partialY d.p z*ψ z)-(d.p z/(d.eta z.2)^2)*(ψ z)^2≤
      d.p z*(d.B z)^2
    simpa only [mul_assoc] using hh)
  simp only [Pi.sub_apply] at hb
  erw [integral_sub h1 h2,integral_const_mul] at hb
  linarith
theorem price_component_dual_bound (d : TorusLSVData)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpψ : PeriodicXY ψ d.Lx d.Ly) :
    -2*(∫ z, d.calibratedDensity z*(partialX ψ z+d.centeredPriceShift z*ψ z)
      ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.calibratedDensity z/d.a z.1)*(ψ z)^2 ∂rectangleMeasure d.Lx d.Ly) ≤ (∫ z, d.p z*(d.A z)^2 ∂rectangleMeasure d.Lx d.Ly) := by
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
  have h3c : Continuous (fun z => d.p z*(d.A z)^2) :=
    d.sp.continuous.mul (d.smooth_A.continuous.pow 2)
  have h3 : Integrable (fun z => d.p z*(d.A z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => d.p (x,y)*(d.A (x,y))^2) h3c
  have hb := integral_mono (h1.sub h2) h3 (fun z => by
    have hh := fisher_dual_pointwise (F z/d.a z.1) (partialX F z-R z*F z) (ψ z)
      (div_pos (mul_pos (d.w_pos z) (d.pp z)) (d.pa z.1))
    rw [d.calibratedDensity_centered_energy] at hh
    change 2*((partialX F z-R z*F z)*ψ z)-(F z/d.a z.1)*(ψ z)^2≤d.p z*(d.A z)^2
    simpa only [mul_assoc] using hh)
  simp only [Pi.sub_apply] at hb
  erw [integral_sub h1 h2,integral_const_mul] at hb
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

/-- Two independent tests share ONE total dissipation budget; the constant
is not doubled. Both component bounds come from the actual finite IBPs. -/
theorem total_dissipation_dual_bound (d : TorusLSVData)
    (ψ χ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    (hpψ : PeriodicXY ψ d.Lx d.Ly) (hpχ : PeriodicXY χ d.Lx d.Ly) :
    (-2*(∫ z, d.calibratedDensity z*(partialX ψ z+d.centeredPriceShift z*ψ z)
      ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.calibratedDensity z/d.a z.1)*(ψ z)^2 ∂rectangleMeasure d.Lx d.Ly))+
    (-2*(∫ z, d.p z*partialY χ z ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.p z/(d.eta z.2)^2)*(χ z)^2 ∂rectangleMeasure d.Lx d.Ly)) ≤ d.dissipation := by
  have hx := d.price_component_dual_bound ψ hψ hpψ
  have hy := d.factor_component_dual_bound χ hχ hpχ
  have hiA : Integrable (fun z => d.p z*(d.A z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => d.p (x,y)*(d.A (x,y))^2)
      (d.sp.continuous.mul (d.smooth_A.continuous.pow 2))
  have hiB : Integrable (fun z => d.p z*(d.B z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => d.p (x,y)*(d.B (x,y))^2)
      (d.sp.continuous.mul (d.smooth_B.continuous.pow 2))
  have hd := rectIntegral_eq_product_integral d.Lx d.Ly
    (fun z => d.p z*((d.A z)^2+(d.B z)^2))
    (d.sp.continuous.mul ((d.smooth_A.continuous.pow 2).add (d.smooth_B.continuous.pow 2)))
  change d.dissipation=∫ z, d.p z*((d.A z)^2+(d.B z)^2) ∂rectangleMeasure d.Lx d.Ly at hd
  rw [hd]
  simp_rw [mul_add]
  erw [integral_add hiA hiB]
  simpa only [mul_add] using add_le_add hx hy

/-- Split form used by the three strongly converging price coefficients. -/
theorem total_dissipation_dual_split_bound (d : TorusLSVData)
    (ψ χ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    (hpψ : PeriodicXY ψ d.Lx d.Ly) (hpχ : PeriodicXY χ d.Lx d.Ly) :
    (-2*(∫ z, d.calibratedDensity z*partialX ψ z ∂rectangleMeasure d.Lx d.Ly)-
      2*(∫ z, (d.centeredPriceShift z*d.calibratedDensity z)*ψ z ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.calibratedDensity z/d.a z.1)*(ψ z)^2 ∂rectangleMeasure d.Lx d.Ly))+
    (-2*(∫ z, d.p z*partialY χ z ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.p z/(d.eta z.2)^2)*(χ z)^2 ∂rectangleMeasure d.Lx d.Ly)) ≤ d.dissipation := by
  have hh := d.total_dissipation_dual_bound ψ χ hψ hχ hpψ hpχ
  have hi1 : Integrable (fun z => d.calibratedDensity z*partialX ψ z) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => d.calibratedDensity (x,y)*partialX ψ (x,y))
      (d.smooth_calibratedDensity.continuous.mul (smooth_partialX _ hψ).continuous)
  have hi2 : Integrable (fun z => (d.centeredPriceShift z*d.calibratedDensity z)*ψ z) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => (d.centeredPriceShift (x,y)*d.calibratedDensity (x,y))*ψ (x,y))
      ((d.smooth_centeredPriceShift.continuous.mul d.smooth_calibratedDensity.continuous).mul hψ.continuous)
  have he : (∫ z, d.calibratedDensity z*(partialX ψ z+d.centeredPriceShift z*ψ z) ∂rectangleMeasure d.Lx d.Ly)=
      (∫ z, d.calibratedDensity z*partialX ψ z ∂rectangleMeasure d.Lx d.Ly)+
      (∫ z, (d.centeredPriceShift z*d.calibratedDensity z)*ψ z ∂rectangleMeasure d.Lx d.Ly) := by
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by dsimp only; ring)
  rw [he] at hh
  linarith
end TorusLSVData
end
end LSV
