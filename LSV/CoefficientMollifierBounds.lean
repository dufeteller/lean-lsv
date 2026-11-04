import LSV.GaussianInverseFactorBudget

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Cutting off and shifting a one-sided drift preserves a quadratic
Lyapunov bound. Large negative inward drifts are not bounded in absolute
value here. B is only a bound on the fixed interval [-3,3]. -/
theorem cutoff_shift_one_sided_drift
    (y z c b Cd B : ℝ) (hz : |z|≤1) (hc : 0≤c) (hc1 : c≤1)
    (hCd : 0≤Cd) (hB : 0≤B)
    (hb : (y-z)*b≤Cd*(1+(y-z)^2))
    (hlocal : |y-z|≤3 → |b|≤B) :
    y*(c*b)≤(6*Cd+2*B)*(1+y^2) := by
  by_cases hy : |y|≤2
  · have hu : |y-z|≤3 := (abs_sub y z).trans (by linarith)
    have hcb : |c*b|≤B := by
      rw [abs_mul,abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left (hlocal hu) hc).trans (by nlinarith)
    have hbnd : |y*(c*b)|≤2*B := by
      rw [abs_mul]
      exact mul_le_mul hy hcb (abs_nonneg _) (by norm_num)
    have hp := le_abs_self (y*(c*b))
    nlinarith [sq_nonneg y,mul_nonneg hCd (sq_nonneg y),mul_nonneg hB (sq_nonneg y)]
  · have hy2 : 2 < |y| := lt_of_not_ge hy
    have hu0 : y-z≠0 := by
      intro he
      have he' : y=z := sub_eq_zero.mp he
      rw [he'] at hy2
      linarith
    have hr : 0≤y/(y-z) ∧ y/(y-z)≤2 := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy2
        have hu : 0<y-z := by linarith [(abs_le.mp hz).2]
        exact ⟨div_nonneg hy0 hu.le,(div_le_iff₀ hu).mpr (by linarith [(abs_le.mp hz).2])⟩
      · rw [abs_of_neg hy0] at hy2
        have hu : y-z<0 := by linarith [(abs_le.mp hz).1]
        exact ⟨div_nonneg_of_nonpos hy0.le hu.le,(div_le_iff_of_neg hu).mpr (by linarith [(abs_le.mp hz).1])⟩
    have hrc0 : 0≤y/(y-z)*c := mul_nonneg hr.1 hc
    have hrc2 : y/(y-z)*c≤2 :=
      (mul_le_mul_of_nonneg_left hc1 hr.1).trans (by simpa using hr.2)
    have he : (y/(y-z)*c)*((y-z)*b)=y*(c*b) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left hb hrc0
    rw [he] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hrc2 (show 0≤Cd*(1+(y-z)^2) by positivity)
    have hz2 : z^2≤1 := by nlinarith [sq_abs z,abs_nonneg z]
    have hu2 : (y-z)^2≤2*y^2+2 := by nlinarith [sq_nonneg (y+z)]
    have h₃ := mul_le_mul_of_nonneg_left hu2 (show 0≤2*Cd by positivity)
    nlinarith [mul_nonneg hB (sq_nonneg y),mul_nonneg hCd (sq_nonneg y)]

/-- The space-time mollification written using the probability measure
of its nonnegative unit-mass kernel. The factor cutoff is applied first,
exactly as in the book. -/
def mollifiedFactorDrift (ν : Measure (ℝ × ℝ)) (b : ℝ × ℝ → ℝ)
    (χ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ u, χ (y-u.2)*b (t-u.1,y-u.2) ∂ν

/-- Integrability of the mollified drift follows from the primitive
Gaussian envelope and kernel support; it is not an additional premise. -/
theorem mollifiedFactorDrift_integrable
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (b : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (hb : Measurable b) (hχ : Measurable χ)
    (hc : ∀ y, 0≤χ y ∧ χ y≤1) (hs : ∀ᵐ u ∂ν, |u.2|≤1)
    (C e : ℝ) (hC : 0≤C) (he : 0≤e)
    (hgrowth : ∀ t y, |b (t,y)|≤C*Real.exp (e*y^2)) (t y : ℝ) :
    Integrable (fun u : ℝ × ℝ => χ (y-u.2)*b (t-u.1,y-u.2)) ν := by
  have hm : Measurable (fun u : ℝ × ℝ => χ (y-u.2)*b (t-u.1,y-u.2)) := by fun_prop
  apply (integrable_const (C*Real.exp (e*(|y|+1)^2))).mono' hm.aestronglyMeasurable
  filter_upwards [hs] with u hu
  have hshift : |y-u.2|≤|y|+1 := (abs_sub y u.2).trans (by linarith)
  have hsq : (y-u.2)^2≤(|y|+1)^2 := by nlinarith [sq_abs (y-u.2),abs_nonneg (y-u.2),abs_nonneg y]
  have hbound := (hgrowth (t-u.1) (y-u.2)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq he)) hC)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hc _).1]
  have hmul := mul_le_mul_of_nonneg_left hbound (hc (y-u.2)).1
  exact hmul.trans (mul_le_of_le_one_left (by positivity) (hc _).2)

/-- A genuine convolution bound under the book's one-sided drift and
sub-Gaussian envelope. No derivative of b is used. -/
theorem mollifiedFactorDrift_one_sided
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (b : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (hb : Measurable b) (hχ : Measurable χ)
    (hc : ∀ y, 0≤χ y ∧ χ y≤1) (hs : ∀ᵐ u ∂ν, |u.2|≤1)
    (Cd C e : ℝ) (hCd : 0≤Cd) (hC : 0≤C) (he : 0≤e)
    (hgrowth : ∀ t y, |b (t,y)|≤C*Real.exp (e*y^2))
    (hdrift : ∀ t y, y*b (t,y)≤Cd*(1+y^2)) (t y : ℝ) :
    y*mollifiedFactorDrift ν b χ t y≤(6*Cd+2*C*Real.exp (9*e))*(1+y^2) := by
  have hlocal (t u : ℝ) (hu : |u|≤3) : |b (t,u)|≤C*Real.exp (9*e) := by
    have hsq : u^2≤9 := by nlinarith [sq_abs u,abs_nonneg u]
    exact (hgrowth t u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsq he])) hC)
  have hi := mollifiedFactorDrift_integrable ν b χ hb hχ hc hs C e hC he hgrowth t y
  have hbound : ∀ᵐ u ∂ν, y*(χ (y-u.2)*b (t-u.1,y-u.2))≤
      (6*Cd+2*C*Real.exp (9*e))*(1+y^2) := by
    filter_upwards [hs] with u hu
    have hh := cutoff_shift_one_sided_drift y u.2 (χ (y-u.2)) (b (t-u.1,y-u.2))
      Cd (C*Real.exp (9*e)) hu (hc _).1 (hc _).2 hCd (by positivity)
      (hdrift (t-u.1) (y-u.2)) (hlocal (t-u.1) (y-u.2))
    nlinarith
  have hh := integral_mono_ae (hi.const_mul y) (integrable_const _) hbound
  simpa only [integral_const_mul,integral_const,probReal_univ,one_smul,mul_assoc,mollifiedFactorDrift] using hh

/-- A precise sub-Gaussian envelope for the cutoff convolution. Constants
are uniform in the time center, smoothing scale <=1, and cutoff radius. -/
theorem mollifiedFactorDrift_envelope
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (b : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (hb : Measurable b) (hχ : Measurable χ)
    (hc : ∀ y, 0≤χ y ∧ χ y≤1) (hs : ∀ᵐ u ∂ν, |u.2|≤1)
    (C e : ℝ) (hC : 0≤C) (he : 0≤e)
    (hgrowth : ∀ t y, |b (t,y)|≤C*Real.exp (e*y^2)) (t y : ℝ) :
    |mollifiedFactorDrift ν b χ t y|≤(C*Real.exp (2*e))*Real.exp ((2*e)*y^2) := by
  have hi := mollifiedFactorDrift_integrable ν b χ hb hχ hc hs C e hC he hgrowth t y
  have hbound : ∀ᵐ u ∂ν, |χ (y-u.2)*b (t-u.1,y-u.2)|≤
      (C*Real.exp (2*e))*Real.exp ((2*e)*y^2) := by
    filter_upwards [hs] with u hu
    have hz2 : u.2^2≤1 := by nlinarith [sq_abs u.2,abs_nonneg u.2]
    have hsq : (y-u.2)^2≤2*y^2+2 := by nlinarith [sq_nonneg (y+u.2)]
    have hexp : Real.exp (e*(y-u.2)^2)≤Real.exp (2*e)*Real.exp ((2*e)*y^2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsq he])
    have hh := (hgrowth (t-u.1) (y-u.2)).trans (mul_le_mul_of_nonneg_left hexp hC)
    rw [abs_mul,abs_of_nonneg (hc _).1]
    have hcut : χ (y-u.2)*|b (t-u.1,y-u.2)|≤|b (t-u.1,y-u.2)| :=
      mul_le_of_le_one_left (abs_nonneg _) (hc _).2
    exact hcut.trans (by simpa only [mul_assoc] using hh)
  have hh := integral_mono_ae hi.abs (integrable_const _) hbound
  have hab := abs_integral_le_integral_abs (f:=fun u : ℝ × ℝ => χ (y-u.2)*b (t-u.1,y-u.2)) (μ:=ν)
  exact hab.trans (by simpa only [integral_const,probReal_univ,one_smul,mollifiedFactorDrift] using hh)

/-- G0 growth, uniform in the time variable, for a real factor coefficient. -/
def FactorSubGaussianGrowth (b : ℝ × ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0<e → ∃ C : ℝ, 0≤C ∧ ∀ t y, |b (t,y)|≤C*Real.exp (e*y^2)

/-- Every approximation in the family has the same G0 constants. There
is no hidden uniform bound on the original drift or its derivative. -/
theorem mollifiedFactorDrift_uniform_growth
    (ν : ℕ → Measure (ℝ × ℝ)) [∀ n, IsProbabilityMeasure (ν n)]
    (b : ℝ × ℝ → ℝ) (χ : ℕ → ℝ → ℝ) (hb : Measurable b)
    (hχ : ∀ n, Measurable (χ n)) (hc : ∀ n y, 0≤χ n y ∧ χ n y≤1)
    (hs : ∀ n, ∀ᵐ u ∂ν n, |u.2|≤1) (hgrowth : FactorSubGaussianGrowth b) :
    ∀ e : ℝ, 0<e → ∃ C : ℝ, 0≤C ∧ ∀ n t y,
      |mollifiedFactorDrift (ν n) b (χ n) t y|≤C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨C,hC,hbnd⟩ := hgrowth (e/2) (half_pos he)
  refine ⟨C*Real.exp e,by positivity,?_⟩
  intro n t y
  have hh := mollifiedFactorDrift_envelope (ν n) b (χ n) hb (hχ n) (hc n) (hs n)
    C (e/2) hC (half_pos he).le hbnd t y
  simpa only [mul_div_cancel₀ e (by norm_num : (2:ℝ)≠0)] using hh

/-- A single Lyapunov drift constant is derived for the entire mollifier
family directly from H3, using its G0 envelope only near the origin. -/
theorem mollifiedFactorDrift_uniform_one_sided
    (ν : ℕ → Measure (ℝ × ℝ)) [∀ n, IsProbabilityMeasure (ν n)]
    (b : ℝ × ℝ → ℝ) (χ : ℕ → ℝ → ℝ) (hb : Measurable b)
    (hχ : ∀ n, Measurable (χ n)) (hc : ∀ n y, 0≤χ n y ∧ χ n y≤1)
    (hs : ∀ n, ∀ᵐ u ∂ν n, |u.2|≤1) (hgrowth : FactorSubGaussianGrowth b)
    (Cd : ℝ) (hCd : 0≤Cd) (hdrift : ∀ t y, y*b (t,y)≤Cd*(1+y^2)) :
    ∃ D : ℝ, 0≤D ∧ ∀ n t y, y*mollifiedFactorDrift (ν n) b (χ n) t y≤D*(1+y^2) := by
  obtain ⟨C,hC,hbound⟩ := hgrowth 1 (by norm_num)
  refine ⟨6*Cd+2*C*Real.exp (9*1),by positivity,?_⟩
  intro n t y
  exact mollifiedFactorDrift_one_sided (ν n) b (χ n) hb (hχ n) (hc n) (hs n)
    Cd C 1 hCd hC (by norm_num) hbound hdrift t y

end
end LSV
