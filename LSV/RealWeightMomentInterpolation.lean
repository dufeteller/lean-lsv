import LSV.RootWeightedIntegralEstimate

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Natural moments of a nonnegative weight imply every nonnegative real
moment. This is only used in the G0 branch, where all natural moments have
already been derived; no new moment is assumed of the original data. -/
theorem integrable_real_weight_of_nat_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (p w : Ω→ℝ) (hp : Integrable p μ)
    (hp0 : ∀ᵐ x ∂μ,0≤p x) (hw0 : ∀ᵐ x ∂μ,0≤w x)
    (hwm : AEStronglyMeasurable w μ)
    (hm : ∀ k : ℕ,Integrable (fun x=>(w x)^k*p x) μ)
    (s : ℝ) (hs : 0≤s) : Integrable (fun x=>p x*(w x)^s) μ := by
  obtain ⟨k,hk⟩:=exists_nat_gt s
  apply (hp.add (hm k)).mono' (hp.aestronglyMeasurable.mul (hwm.aemeasurable.pow_const s).aestronglyMeasurable)
  filter_upwards [hp0,hw0] with x hpx hwx
  have hw : (w x)^s≤1+(w x)^k := by
    by_cases h1 : w x≤1
    · exact (Real.rpow_le_one hwx h1 hs).trans (by linarith [pow_nonneg hwx k])
    · have hpow:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hk.le
      rw [Real.rpow_natCast] at hpow
      linarith
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpx (Real.rpow_nonneg hwx _))]
  have hh:=mul_le_mul_of_nonneg_left hw hpx
  simpa only [Pi.add_apply,mul_add,mul_one,mul_comm] using hh

end
end LSV
