import LSV.WeakEntropyLimit
open MeasureTheory
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def fiveDualDensity (A B C D H : Ω → ℝ) (w : Ω) : ℝ :=
  (-2*A w-2*B w-C w)+(-2*D w-H w)

theorem fiveDualDensity_integrable (A B C D H : Ω → ℝ)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ)
    (hD : Integrable D μ) (hH : Integrable H μ) : Integrable (fiveDualDensity A B C D H) μ :=
  (((hA.const_mul (-2)).sub (hB.const_mul 2)).sub hC).add ((hD.const_mul (-2)).sub hH)

theorem fiveDualDensity_integral (A B C D H : Ω → ℝ)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ)
    (hD : Integrable D μ) (hH : Integrable H μ) :
    (∫ w, fiveDualDensity A B C D H w ∂μ)=
      (-2*(∫ w, A w ∂μ)-2*(∫ w, B w ∂μ)-(∫ w, C w ∂μ))+
        (-2*(∫ w, D w ∂μ)-(∫ w, H w ∂μ)) := by
  unfold fiveDualDensity
  erw [integral_add (((hA.const_mul (-2)).sub (hB.const_mul 2)).sub hC)
    ((hD.const_mul (-2)).sub hH),
    integral_sub ((hA.const_mul (-2)).sub (hB.const_mul 2)) hC,
    integral_sub (hA.const_mul (-2)) (hB.const_mul 2),
    integral_sub (hD.const_mul (-2)) hH]
  simp only [integral_const_mul]

theorem weighted_fiveDualDensity_integral (A B C D H f : Ω → ℝ)
    (hA : Integrable (fun w => f w*A w) μ) (hB : Integrable (fun w => f w*B w) μ)
    (hC : Integrable (fun w => f w*C w) μ) (hD : Integrable (fun w => f w*D w) μ)
    (hH : Integrable (fun w => f w*H w) μ) :
    (∫ w, f w*fiveDualDensity A B C D H w ∂μ)=
      (-2*(∫ w, f w*A w ∂μ)-2*(∫ w, f w*B w ∂μ)-(∫ w, f w*C w ∂μ))+
        (-2*(∫ w, f w*D w ∂μ)-(∫ w, f w*H w ∂μ)) := by
  have he : (fun w => f w*fiveDualDensity A B C D H w)=
      fiveDualDensity (fun w => f w*A w) (fun w => f w*B w) (fun w => f w*C w)
        (fun w => f w*D w) (fun w => f w*H w) := by
    funext w; dsimp [fiveDualDensity]; ring
  rw [he]
  exact fiveDualDensity_integral _ _ _ _ _ hA hB hC hD hH
end
end LSV
