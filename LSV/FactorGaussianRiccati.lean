import LSV.FactorGaussianLyapunov

open Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def factorRiccatiDenominator (C η l₀ t : ℝ) : ℝ :=
  (1/l₀+2*η^2/C)*Real.exp (C*t)-2*η^2/C

def factorRiccati (C η l₀ : ℝ) (t : ℝ) : ℝ :=
  1/factorRiccatiDenominator C η l₀ t

theorem factorRiccatiDenominator_positive (C η l₀ t : ℝ)
    (hC : 0<C) (hl : 0<l₀) (ht : 0≤t) :
    0<factorRiccatiDenominator C η l₀ t := by
  have hExp : 1≤Real.exp (C*t) := Real.one_le_exp (mul_nonneg hC.le ht)
  have hq : 0≤2*η^2/C := div_nonneg (by positivity) hC.le
  have hlInv : 0<1/l₀ := one_div_pos.mpr hl
  have hh := mul_le_mul_of_nonneg_left hExp (show 0≤1/l₀+2*η^2/C by positivity)
  dsimp [factorRiccatiDenominator]
  nlinarith

theorem factorRiccati_positive (C η l₀ t : ℝ)
    (hC : 0<C) (hl : 0<l₀) (ht : 0≤t) :
    0<factorRiccati C η l₀ t :=
  one_div_pos.mpr (factorRiccatiDenominator_positive C η l₀ t hC hl ht)

theorem factorRiccati_initial (C η l₀ : ℝ) (hl : 0<l₀) :
    factorRiccati C η l₀ 0=l₀ := by
  simp [factorRiccati,factorRiccatiDenominator]

theorem factorRiccati_derivative (C η l₀ t : ℝ)
    (hC : 0<C) (hl : 0<l₀) (ht : 0≤t) :
    HasDerivAt (factorRiccati C η l₀)
      (-C*factorRiccati C η l₀ t-2*η^2*(factorRiccati C η l₀ t)^2) t := by
  have he := (((hasDerivAt_id t).const_mul C).exp.const_mul (1/l₀+2*η^2/C)).sub_const (2*η^2/C)
  have hd : HasDerivAt (factorRiccatiDenominator C η l₀)
      ((1/l₀+2*η^2/C)*(Real.exp (C*t)*C)) t := by
    convert he using 1 <;> first | rfl | simp
  have hpos := factorRiccatiDenominator_positive C η l₀ t hC hl ht
  have hi := hd.inv (ne_of_gt hpos)
  have hi' : HasDerivAt (factorRiccati C η l₀)
      (-((1/l₀+2*η^2/C)*(Real.exp (C*t)*C))/factorRiccatiDenominator C η l₀ t^2) t := by
    convert hi using 1
    funext s
    simp [factorRiccati,one_div]
  convert hi' using 1
  dsimp [factorRiccati]
  field_simp
  dsimp [factorRiccatiDenominator]
  field_simp
  <;> ring

theorem factorRiccati_uniform_lower (C η l₀ T t : ℝ)
    (hC : 0<C) (hl : 0<l₀) (ht : t∈Icc 0 T) :
    0<factorRiccati C η l₀ T ∧
      factorRiccati C η l₀ T≤factorRiccati C η l₀ t := by
  have hT : 0≤T := ht.1.trans ht.2
  have htpos := factorRiccatiDenominator_positive C η l₀ t hC hl ht.1
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC.le)
  have hD : factorRiccatiDenominator C η l₀ t≤factorRiccatiDenominator C η l₀ T := by
    dsimp [factorRiccatiDenominator]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hExp (by positivity)) _
  refine ⟨factorRiccati_positive C η l₀ T hC hl hT,?_⟩
  exact one_div_le_one_div_of_le htpos hD
theorem factorRiccati_contDiffOn (C η l₀ T : ℝ) (hC : 0<C) (hl : 0<l₀) :
    ContDiffOn ℝ ∞ (factorRiccati C η l₀) (Icc 0 T) := by
  have hD : ContDiff ℝ ∞ (factorRiccatiDenominator C η l₀) := by
    change ContDiff ℝ ∞ (fun t => (1/l₀+2*η^2/C)*Real.exp (C*t)-2*η^2/C)
    exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).sub contDiff_const
  change ContDiffOn ℝ ∞ (fun t => 1/factorRiccatiDenominator C η l₀ t) (Icc 0 T)
  exact contDiffOn_const.div hD.contDiffOn
    (fun t ht => ne_of_gt (factorRiccatiDenominator_positive C η l₀ t hC hl ht.1))

/-- The profile and its Taylor coefficients are absolutely continuous
on the required time interval. No global regularity across a negative-time
pole of the Riccati formula is assumed. -/
theorem factorRiccati_power_coefficient_AC (C η l₀ T : ℝ) (hC : 0<C) (hl : 0<l₀)
    (hT : 0≤T) (k : ℕ) :
    AbsolutelyContinuousOnInterval
      (fun t => (factorRiccati C η l₀ t)^k/(Nat.factorial k : ℝ)) 0 T := by
  have hc := ((factorRiccati_contDiffOn C η l₀ T hC hl).pow k).div_const (Nat.factorial k : ℝ)
  have hc1 : ContDiffOn ℝ 1
      (fun t => (factorRiccati C η l₀ t)^k/(Nat.factorial k : ℝ)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact hc.of_le (by simp)
  exact hc1.absolutelyContinuousOnInterval
end
end LSV
