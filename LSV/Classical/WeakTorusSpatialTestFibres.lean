import LSV.WeakTorusFullFibres

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fubini assembles the full one-dimensional weak fibres into a genuine
spatial test identity on the rectangle. -/
theorem rectangle_price_weak_test_of_full_fibres (Lx Ly : ℝ)
    (p D : ℝ×ℝ→ℝ) (hp : Integrable p (rectangleMeasure Lx Ly))
    (hD : Integrable D (rectangleMeasure Lx Ly))
    (hw : ∀ᵐ y ∂volume.restrict (Icc 0 Ly),HasPeriodicIntervalWeakDerivative Lx
      (fun x=>p (x,y)) (fun x=>D (x,y)))
    (ψ : ℝ×ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (htrace : ∀ y,ψ (Lx,y)=ψ (0,y)) :
    (∫ z,D z*ψ z ∂rectangleMeasure Lx Ly)=
      -(∫ z,p z*partialX ψ z ∂rectangleMeasure Lx Ly) := by
  have hb (F : ℝ×ℝ→ℝ) (hF : Continuous F) (q : ℝ×ℝ→ℝ)
      (hq : Integrable q (rectangleMeasure Lx Ly)) :
      Integrable (fun z=>q z*F z) (rectangleMeasure Lx Ly) := by
    obtain ⟨B,hB⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
    apply hq.mul_bdd hF.aestronglyMeasurable
    have hm : ∀ᵐ z ∂rectangleMeasure Lx Ly,z∈Icc 0 Lx ×ˢ Icc 0 Ly :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
        ((ae_restrict_mem measurableSet_Icc).mono (fun x hx=>
          (ae_restrict_mem measurableSet_Icc).mono (fun y hy=>⟨hx,hy⟩)))
    exact hm.mono (fun z hz=>hB z hz)
  have hiD:=hb ψ hψ.continuous D hD
  have hip:=hb (partialX ψ) (smooth_partialX ψ hψ).continuous p hp
  dsimp only [rectangleMeasure]
  rw [integral_prod_symm _ hiD,integral_prod_symm _ hip,←integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with y hy
  have hc : ContDiff ℝ ∞ (fun x : ℝ=>ψ (x,y)):=hψ.comp (contDiff_id.prodMk contDiff_const)
  have hd : deriv (fun x : ℝ=>ψ (x,y))=fun x=>partialX ψ (x,y):=
    funext (fun x=>(smooth_slice_derivative_x ψ hψ x y).deriv)
  have he:=hy.2.2 (fun x=>ψ (x,y)) hc (htrace y)
  simpa only [hd] using he

theorem rectangle_factor_weak_test_of_full_fibres (Lx Ly : ℝ)
    (p D : ℝ×ℝ→ℝ) (hp : Integrable p (rectangleMeasure Lx Ly))
    (hD : Integrable D (rectangleMeasure Lx Ly))
    (hw : ∀ᵐ x ∂volume.restrict (Icc 0 Lx),HasPeriodicIntervalWeakDerivative Ly
      (fun y=>p (x,y)) (fun y=>D (x,y)))
    (ψ : ℝ×ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (htrace : ∀ x,ψ (x,Ly)=ψ (x,0)) :
    (∫ z,D z*ψ z ∂rectangleMeasure Lx Ly)=
      -(∫ z,p z*partialY ψ z ∂rectangleMeasure Lx Ly) := by
  have hb (F : ℝ×ℝ→ℝ) (hF : Continuous F) (q : ℝ×ℝ→ℝ)
      (hq : Integrable q (rectangleMeasure Lx Ly)) :
      Integrable (fun z=>q z*F z) (rectangleMeasure Lx Ly) := by
    obtain ⟨B,hB⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
    apply hq.mul_bdd hF.aestronglyMeasurable
    have hm : ∀ᵐ z ∂rectangleMeasure Lx Ly,z∈Icc 0 Lx ×ˢ Icc 0 Ly :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
        ((ae_restrict_mem measurableSet_Icc).mono (fun x hx=>
          (ae_restrict_mem measurableSet_Icc).mono (fun y hy=>⟨hx,hy⟩)))
    exact hm.mono (fun z hz=>hB z hz)
  have hiD:=hb ψ hψ.continuous D hD
  have hip:=hb (partialY ψ) (smooth_partialY ψ hψ).continuous p hp
  dsimp only [rectangleMeasure]
  rw [integral_prod _ hiD,integral_prod _ hip,←integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  have hc : ContDiff ℝ ∞ (fun y : ℝ=>ψ (x,y)):=hψ.comp (contDiff_const.prodMk contDiff_id)
  have hd : deriv (fun y : ℝ=>ψ (x,y))=fun y=>partialY ψ (x,y):=
    funext (fun y=>(smooth_slice_derivative_y ψ hψ x y).deriv)
  have he:=hx.2.2 (fun y=>ψ (x,y)) hc (htrace x)
  simpa only [hd] using he

/-- All smooth spatial tests share ONE exceptional set of times. This is
obtained from the full interval fibres, not by interchanging an uncountable
family with an almost-everywhere quantifier. -/
theorem periodic_price_full_spatial_tests_timewise (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ×(ℝ×ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure T,
      Integrable (fun z=>p (t,z)) (rectangleMeasure Lx Ly) ∧
      Integrable (fun z=>D (t,z)) (rectangleMeasure Lx Ly) ∧
      ∀ ψ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→(∀ y,ψ (Lx,y)=ψ (0,y))→
        (∫ z,D (t,z)*ψ z ∂rectangleMeasure Lx Ly)=
          -(∫ z,p (t,z)*partialX ψ z ∂rectangleMeasure Lx Ly) := by
  have hf:=periodic_price_full_weak_fibres T Lx Ly hLx hLy p D hw
  have ht:=Measure.ae_ae_of_ae_prod hf
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,ht] with t hpt hDt hft
  exact ⟨hpt,hDt,fun ψ hψ htrace=>rectangle_price_weak_test_of_full_fibres Lx Ly
    (fun z=>p (t,z)) (fun z=>D (t,z)) hpt hDt hft ψ hψ htrace⟩

theorem periodic_factor_full_spatial_tests_timewise (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ×(ℝ×ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1)) :
    ∀ᵐ t ∂activeTimeMeasure T,
      Integrable (fun z=>p (t,z)) (rectangleMeasure Lx Ly) ∧
      Integrable (fun z=>D (t,z)) (rectangleMeasure Lx Ly) ∧
      ∀ ψ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→(∀ x,ψ (x,Ly)=ψ (x,0))→
        (∫ z,D (t,z)*ψ z ∂rectangleMeasure Lx Ly)=
          -(∫ z,p (t,z)*partialY ψ z ∂rectangleMeasure Lx Ly) := by
  have hf:=periodic_factor_full_weak_fibres T Lx Ly hLx hLy p D hw
  have ht:=Measure.ae_ae_of_ae_prod hf
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,ht] with t hpt hDt hft
  exact ⟨hpt,hDt,fun ψ hψ htrace=>rectangle_factor_weak_test_of_full_fibres Lx Ly
    (fun z=>p (t,z)) (fun z=>D (t,z)) hpt hDt hft ψ hψ htrace⟩

end
end LSV
