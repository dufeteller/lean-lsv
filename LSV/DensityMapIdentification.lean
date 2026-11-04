import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter
set_option autoImplicit false
namespace LSV

/-- Pushforward does not lose density information when a Borel left inverse
exists off a null set of the reference measure. No pointwise inverse on a
periodic seam is required. -/
theorem density_ae_eq_of_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (F : X → Y) (G : Y → X)
    (hF : Measurable F) (hG : Measurable G) (hleft : (G ∘ F)=ᵐ[μ] id)
    (f g : X → ℝ) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf0 : ∀ᵐ x ∂μ, 0≤f x) (hg0 : ∀ᵐ x ∂μ, 0≤g x)
    (he : Measure.map F (μ.withDensity (fun x => ENNReal.ofReal (f x)))=
      Measure.map F (μ.withDensity (fun x => ENNReal.ofReal (g x)))) : f=ᵐ[μ] g := by
  have hback (u : X → ℝ) :
      Measure.map G (Measure.map F (μ.withDensity (fun x => ENNReal.ofReal (u x))))=
        μ.withDensity (fun x => ENNReal.ofReal (u x)) := by
    rw [Measure.map_map hG hF]
    rw [Measure.map_congr ((withDensity_absolutelyContinuous μ _).ae_eq hleft),Measure.map_id]
  have hw := congrArg (Measure.map G) he
  rw [hback f,hback g] at hw
  have h := (withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal hg.ennreal_ofReal).mp hw
  filter_upwards [h,hf0,hg0] with x hx hfx hgx
  have hh := congrArg ENNReal.toReal hx
  simpa only [ENNReal.toReal_ofReal hfx,ENNReal.toReal_ofReal hgx] using hh

end LSV
