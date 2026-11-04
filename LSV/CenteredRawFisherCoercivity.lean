import LSV.Centering
import LSV.ConditionalProbabilityDensity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A centered weighted Fisher energy also controls the raw mean-zero score,
with the exact additional inverse-weight mean. Raw Fisher integrability is
DERIVED by expanding the square, and is not an input. The inverse-weight
mean can be unbounded when used fibrewise. -/
theorem centered_raw_fisher_bound [IsProbabilityMeasure μ]
    (w f : Ω → ℝ)
    (hwpos : ∀ᵐ y ∂μ,0<w y)
    (hw : Integrable w μ) (hiw : Integrable (fun y => (w y)⁻¹) μ)
    (hf : Integrable f μ) (hwf : Integrable (fun y => w y*f y) μ)
    (hwone : (∫ y,w y ∂μ)=1) (hfzero : (∫ y,f y ∂μ)=0)
    (hD : Integrable (fun y => w y*(f y-∫ z,w z*f z ∂μ)^2) μ) :
    Integrable (fun y => w y*(f y)^2) μ ∧
    (∫ y,w y*(f y)^2 ∂μ) ≤
      (∫ y,(w y)⁻¹ ∂μ)*(∫ y,w y*(f y-∫ z,w z*f z ∂μ)^2 ∂μ) := by
  let m := ∫ z,w z*f z ∂μ
  have hexp : (fun y => w y*(f y)^2)=
      (fun y => w y*(f y-m)^2+2*m*(w y*f y)-m^2*w y) := by
    ext y
    ring
  have hi : Integrable (fun y => w y*(f y)^2) μ := by
    rw [hexp]
    exact (hD.add (hwf.const_mul (2*m))).sub (hw.const_mul (m^2))
  have he : (∫ y,w y*(f y)^2 ∂μ)=
      (∫ y,w y*(f y-m)^2 ∂μ)+m^2 := by
    have hplus : Integrable (fun y => w y*(f y-m)^2+2*m*(w y*f y)) μ :=
      hD.add (hwf.const_mul (2*m))
    rw [hexp,integral_sub hplus (hw.const_mul (m^2)),
      integral_add hD (hwf.const_mul (2*m)),integral_const_mul,integral_const_mul,hwone]
    change _+2*m*m-m^2*1=_+m^2
    ring
  have hc := centered_dissipation w f hwpos hw hiw hf hwf hwone hfzero hD
  refine ⟨hi,?_⟩
  rw [he]
  change m^2 ≤ ((∫ y,(w y)⁻¹ ∂μ)-1)*(∫ y,w y*(f y-m)^2 ∂μ) at hc
  change _ ≤ (∫ y,(w y)⁻¹ ∂μ)*(∫ y,w y*(f y-m)^2 ∂μ)
  nlinarith only [hc]

/-- The conditional inverse-weight mean is at least one. This supplies
the positive divisor needed in the preceding coercivity, without a
uniform lower bound on the calibrated weight. -/
theorem calibrated_inverse_weight_mean_ge_one [IsProbabilityMeasure μ]
    (w : Ω → ℝ) (hwpos : ∀ᵐ y ∂μ,0<w y)
    (hw : Integrable w μ) (hiw : Integrable (fun y => (w y)⁻¹) μ)
    (hwone : (∫ y,w y ∂μ)=1) : 1 ≤ ∫ y,(w y)⁻¹ ∂μ := by
  have hcross : (fun y => w y*1*(w y)⁻¹)=ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [hwpos] with y hy
    simp [ne_of_gt hy]
  have hinv : (fun y => w y*((w y)⁻¹)^2)=ᵐ[μ] (fun y => (w y)⁻¹) := by
    filter_upwards [hwpos] with y hy
    field_simp
  have hc := weighted_cauchy_schwarz w (fun _ => 1) (fun y => (w y)⁻¹)
    (hwpos.mono (fun _ hy => hy.le))
    (by simpa only [one_pow,mul_one] using hw)
    ((integrable_const (1:ℝ)).congr hcross.symm) (hiw.congr hinv.symm)
  rw [integral_congr_ae hcross,integral_congr_ae hinv] at hc
  simpa only [one_pow,mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul,hwone] using hc

/-- Dividing by the actual conditional inverse mean gives a perspective
weight suitable for constructing the weak raw price derivative. This is a
weaker auxiliary weight than the original centered one; applying its higher
moments is restricted to classes where those moments have been proved. -/
theorem centered_raw_fisher_divided_bound [IsProbabilityMeasure μ]
    (w f : Ω → ℝ)
    (hwpos : ∀ᵐ y ∂μ,0<w y)
    (hw : Integrable w μ) (hiw : Integrable (fun y => (w y)⁻¹) μ)
    (hf : Integrable f μ) (hwf : Integrable (fun y => w y*f y) μ)
    (hwone : (∫ y,w y ∂μ)=1) (hfzero : (∫ y,f y ∂μ)=0)
    (hD : Integrable (fun y => w y*(f y-∫ z,w z*f z ∂μ)^2) μ) :
    Integrable (fun y => w y*(f y)^2/(∫ z,(w z)⁻¹ ∂μ)) μ ∧
    (∫ y,w y*(f y)^2/(∫ z,(w z)⁻¹ ∂μ) ∂μ) ≤
      ∫ y,w y*(f y-∫ z,w z*f z ∂μ)^2 ∂μ := by
  have hI : 0<∫ z,(w z)⁻¹ ∂μ := lt_of_lt_of_le zero_lt_one
    (calibrated_inverse_weight_mean_ge_one w hwpos hw hiw hwone)
  obtain ⟨hi,hb⟩ := centered_raw_fisher_bound w f hwpos hw hiw hf hwf hwone hfzero hD
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_iff₀ hI).mpr (by simpa only [mul_comm] using hb)

end
end LSV
