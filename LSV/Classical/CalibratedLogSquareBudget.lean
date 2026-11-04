import LSV.CalibratedRootMomentBudgets
import LSV.Classical.OriginalUniformHBudgets

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Young's inequality supplies both integrability and a quantitative
budget for the uncentred price-logarithm source, using the same density. -/
theorem calibrated_log_square_budget {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p w F ell : Ω→ℝ)
    (hp : ∀ᵐ z ∂μ,0≤p z) (hF : ∀ᵐ z ∂μ,0≤F z)
    (he : F=ᵐ[μ](fun z=>p z*w z))
    (hFm : AEStronglyMeasurable F μ) (hellm : AEStronglyMeasurable ell μ)
    (hiw : Integrable (fun z=>p z*(w z)^2) μ)
    (hie : Integrable (fun z=>p z*(ell z)^4) μ)
    (Bw Be : ℝ) (hbw : (∫ z,p z*(w z)^2 ∂μ)≤Bw)
    (hbe : (∫ z,p z*(ell z)^4 ∂μ)≤Be) :
    Integrable (fun z=>F z*(ell z)^2) μ ∧
      (∫ z,F z*(ell z)^2 ∂μ)≤(Bw+Be)/2 := by
  have hd : ∀ᵐ z ∂μ,‖F z*(ell z)^2‖≤(p z*(w z)^2+p z*(ell z)^4)/2 := by
    filter_upwards [hp,hF,he] with z hpz hFz hez
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hFz (sq_nonneg _)),hez]
    have hy : w z*(ell z)^2≤((w z)^2+(ell z)^4)/2 := by
      nlinarith [sq_nonneg (w z-(ell z)^2)]
    nlinarith [mul_le_mul_of_nonneg_left hy hpz]
  have hi := ((hiw.add hie).div_const 2).mono' (hFm.mul (hellm.pow 2)) hd
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi ((hiw.add hie).div_const 2)
    (hd.mono (fun z hz=>(le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Pi.add_apply,Pi.mul_apply,Pi.pow_apply] using hz)))
  change (∫ z,F z*(ell z)^2 ∂μ)≤∫ z,(p z*(w z)^2+p z*(ell z)^4)/2 ∂μ at hh
  rw [integral_div,integral_add hiw hie] at hh
  exact hh.trans (div_le_div_of_nonneg_right (add_le_add hbw hbe) (by norm_num))

end
end LSV
