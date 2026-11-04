import LSV.FiveTermDual
open MeasureTheory
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem represented_pair_integral (U C V H : Ω → ℝ)
    (hU : Integrable U μ) (hC : Integrable C μ) (hV : Integrable V μ) (hH : Integrable H μ) :
    (∫ w, (2*U w-C w)+(2*V w-H w) ∂μ)=
      (2*(∫ w, U w ∂μ)-(∫ w, C w ∂μ))+(2*(∫ w, V w ∂μ)-(∫ w, H w ∂μ)) := by
  erw [integral_add ((hU.const_mul 2).sub hC) ((hV.const_mul 2).sub hH),
    integral_sub (hU.const_mul 2) hC,integral_sub (hV.const_mul 2) hH]
  simp only [integral_const_mul]

theorem weighted_represented_pair_integral (f U C V H : Ω → ℝ)
    (hU : Integrable (fun w => f w*U w) μ) (hC : Integrable (fun w => f w*C w) μ)
    (hV : Integrable (fun w => f w*V w) μ) (hH : Integrable (fun w => f w*H w) μ) :
    (∫ w, f w*((2*U w-C w)+(2*V w-H w)) ∂μ)=
      (2*(∫ w, f w*U w ∂μ)-(∫ w, f w*C w ∂μ))+
        (2*(∫ w, f w*V w ∂μ)-(∫ w, f w*H w ∂μ)) := by
  have he : (fun w => f w*((2*U w-C w)+(2*V w-H w)))=
      (fun w => (2*(f w*U w)-f w*C w)+(2*(f w*V w)-f w*H w)) := by funext w; ring
  rw [he]
  exact represented_pair_integral _ _ _ _ hU hC hV hH

theorem centered_pair_integral (f D B ψ : Ω → ℝ)
    (hD : Integrable (fun w => f w*(D w*ψ w)) μ)
    (hB : Integrable (fun w => f w*(B w*ψ w)) μ) :
    (∫ w, f w*((D w-B w)*ψ w) ∂μ)=
      (∫ w, f w*(D w*ψ w) ∂μ)-(∫ w, f w*(B w*ψ w) ∂μ) := by
  have he : (fun w => f w*((D w-B w)*ψ w))=
      (fun w => f w*(D w*ψ w)-f w*(B w*ψ w)) := by funext w; ring
  rw [he,integral_sub hD hB]
end
end LSV
