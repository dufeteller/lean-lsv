import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter
set_option autoImplicit false
namespace LSV

/-- Fubini's converse for equality of a.e.-measurable real fields. The
measurability needed for the converse is proved using measurable versions. -/
theorem ae_eq_prod_of_ae_fibres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {f g : X × Y → ℝ}
    (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ x ∂μ,(fun y => f (x,y)) =ᵐ[ν] (fun y => g (x,y))) :
    f =ᵐ[μ.prod ν] g := by
  have hh : ∀ᵐ x ∂μ,∀ᵐ y ∂ν,hf.mk f (x,y)=hg.mk g (x,y) := by
    filter_upwards [h,Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with x hx hfx hgx
    filter_upwards [hx,hfx,hgx] with y hy hfy hgy
    exact hfy.symm.trans (hy.trans hgy)
  have he : hf.mk f =ᵐ[μ.prod ν] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).mpr hh
  exact hf.ae_eq_mk.trans (he.trans hg.ae_eq_mk.symm)

end LSV
