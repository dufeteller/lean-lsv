import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

/-- A measurable nonnegative product integrand is integrable from actual
fibre integrability and an integrable bound on the fibre integrals. -/
theorem integrable_nonnegative_prod_of_fibre_bound (f : X×Y→ℝ) (G : X→ℝ)
    (hfm : AEStronglyMeasurable f (μ.prod ν))
    (hf0 : ∀ᵐ z ∂μ.prod ν,0≤f z) (hG : Integrable G μ)
    (hf : ∀ᵐ x ∂μ,Integrable (fun y=>f (x,y)) ν ∧ (∫ y,f (x,y) ∂ν)≤G x) :
    Integrable f (μ.prod ν) ∧ (∫ z,f z ∂μ.prod ν)≤∫ x,G x ∂μ := by
  have hnorm : ∀ᵐ x ∂μ,(∫ y,‖f (x,y)‖ ∂ν)=(∫ y,f (x,y) ∂ν):=by
    filter_upwards [Measure.ae_ae_of_ae_prod hf0] with x hx
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    exact Real.norm_of_nonneg hy
  have hn : Integrable (fun x=>∫ y,‖f (x,y)‖ ∂ν) μ:=by
    apply hG.mono' hfm.norm.integral_prod_right'
    filter_upwards [hf,hnorm] with x hx hn
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),hn]
    exact hx.2
  have hi:=(integrable_prod_iff hfm).mpr ⟨hf.mono (fun _ hx=>hx.1),hn⟩
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact integral_mono_ae hi.integral_prod_left hG (hf.mono (fun _ hx=>hx.2))

end
end LSV
