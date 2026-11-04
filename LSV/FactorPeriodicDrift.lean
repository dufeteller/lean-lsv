import LSV.FactorPeriodicLyapunov

set_option autoImplicit false
namespace LSV
noncomputable section

theorem factorPeriodicU_slope_abs (ω y : ℝ) (hω : 0<ω) :
    |factorPeriodicU₁ ω y|≤2*|y| := by
  have hs := Real.abs_sin_le_abs (x := ω*y)
  rw [abs_mul,abs_of_pos hω] at hs
  have hF : |factorPeriodicF ω y|≤|y| := by
    dsimp [factorPeriodicF]
    rw [abs_div,abs_of_pos hω]
    exact (div_le_iff₀ hω).mpr (by nlinarith)
  have hh := mul_le_mul hF (Real.abs_cos_le_one (ω*y))
    (abs_nonneg _) (abs_nonneg y)
  dsimp [factorPeriodicU₁]
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

/-- The derivative is an outward multiple of y, with multiplier in [0,2].
This preserves the one-sided nature of the original drift assumption. -/
theorem factorPeriodicU_slope_ratio (ω y : ℝ) (hω : 0<ω)
    (hy : |ω*y|≤Real.pi/2) :
    0≤factorPeriodicU₁ ω y/y ∧ factorPeriodicU₁ ω y/y≤2 := by
  have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp hy)
  have ha := factorPeriodicU_slope_abs ω y hω
  rcases lt_trichotomy 0 y with hp | hz | hn
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hω.le hp.le) (show ω*y≤Real.pi by linarith [(abs_le.mp hy).2,Real.pi_pos])
    have hpos : 0≤factorPeriodicU₁ ω y := by
      dsimp [factorPeriodicU₁,factorPeriodicF]; positivity
    refine ⟨div_nonneg hpos hp.le,(div_le_iff₀ hp).mpr ?_⟩
    rw [abs_of_pos hp,abs_of_nonneg hpos] at ha
    linarith
  · subst y
    simp [factorPeriodicU₁,factorPeriodicF]
  · have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_nonpos_of_nonneg_of_nonpos hω.le hn.le)
      (show -Real.pi≤ω*y by linarith [(abs_le.mp hy).1,Real.pi_pos])
    have hneg : factorPeriodicU₁ ω y≤0 := by
      dsimp [factorPeriodicU₁,factorPeriodicF]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg hs hω.le)) hc
    refine ⟨div_nonneg_of_nonpos hneg hn.le,(div_le_iff_of_neg hn).mpr ?_⟩
    rw [abs_of_neg hn,abs_of_nonpos hneg] at ha
    linarith

/-- Original y*b <= Cd(1+y²) implies the outward Lyapunov drift estimate,
without requiring a bound on the inward part of b. -/
theorem factorPeriodicU_drift (ω y b Cd : ℝ) (hω : 0<ω)
    (hy : |ω*y|≤Real.pi/2) (hCd : 0≤Cd)
    (hb : y*b≤Cd*(1+y^2)) :
    b*factorPeriodicU₁ ω y≤2*Cd*(1+y^2) := by
  by_cases hz : y=0
  · subst y; simp [factorPeriodicU₁,factorPeriodicF]; positivity
  obtain ⟨hr0,hr2⟩ := factorPeriodicU_slope_ratio ω y hω hy
  have h₁ := mul_le_mul_of_nonneg_right hb hr0
  have h₂ := mul_le_mul_of_nonneg_left hr2
    (show 0≤Cd*(1+y^2) by positivity)
  have he : y*b*(factorPeriodicU₁ ω y/y)=b*factorPeriodicU₁ ω y := by
    field_simp
  rw [he] at h₁
  nlinarith

theorem factorPeriodicU_drift_uniform (ω y b Cd : ℝ) (hω : 0<ω)
    (hy : |ω*y|≤Real.pi/2) (hCd : 0≤Cd)
    (hb : y*b≤Cd*(1+y^2)) :
    b*factorPeriodicU₁ ω y≤
      (2*Cd*(1+1/(2/Real.pi)^2))*factorPeriodicU ω y := by
  have hk : 0<(2/Real.pi)^2 := by positivity
  have hl := factorPeriodicU_lower ω y hω hy
  have hyb : y^2≤factorPeriodicU ω y/(2/Real.pi)^2 := by
    apply (le_div_iff₀ hk).mpr
    nlinarith
  have hU : 1≤factorPeriodicU ω y := by
    dsimp [factorPeriodicU]; nlinarith [sq_nonneg (factorPeriodicF ω y)]
  have he : (1+1/(2/Real.pi)^2)*factorPeriodicU ω y=
      factorPeriodicU ω y+factorPeriodicU ω y/(2/Real.pi)^2 := by ring
  have hsum : 1+y^2≤(1+1/(2/Real.pi)^2)*factorPeriodicU ω y := by
    rw [he]; linarith
  have hh := mul_le_mul_of_nonneg_left hsum (show 0≤2*Cd by positivity)
  have hd := factorPeriodicU_drift ω y b Cd hω hy hCd hb
  nlinarith

def factorGaussianConstant (Cd ηmax : ℝ) : ℝ :=
  2*Cd*(1+1/(2/Real.pi)^2)+ηmax^2+1

theorem factorGaussianConstant_positive (Cd ηmax : ℝ) (hCd : 0≤Cd) :
    0<factorGaussianConstant Cd ηmax := by
  dsimp [factorGaussianConstant]; positivity

/-- The actual periodic Lyapunov test with the actual Riccati profile now
has a nonpositive generator under the original one-sided drift condition.
The constant depends on Cd and etaMax only, and not on omega or the torus. -/
theorem factorPeriodicGaussian_generator_nonpositive
    (ω y t b η ηmax Cd l₀ : ℝ)
    (hω : 0<ω) (hy : |ω*y|≤Real.pi/2) (ht : 0≤t)
    (hCd : 0≤Cd) (hl : 0<l₀) (hη : 0≤η) (hηmax : η≤ηmax)
    (hb : y*b≤Cd*(1+y^2)) :
    let C := factorGaussianConstant Cd ηmax
    let l := factorRiccati C ηmax l₀ t
    (-C*l-2*ηmax^2*l^2)*factorPeriodicU ω y*Real.exp (l*factorPeriodicU ω y) +
      b*(l*factorPeriodicU₁ ω y*Real.exp (l*factorPeriodicU ω y)) +
      η^2/2*((l*factorPeriodicU₂ ω y+l^2*(factorPeriodicU₁ ω y)^2)*
        Real.exp (l*factorPeriodicU ω y))≤0 := by
  dsimp only
  have hd := factorPeriodicU_drift_uniform ω y b Cd hω hy hCd hb
  obtain ⟨hgen,hquad⟩ := factorPeriodicU_generator_bounds ω y b η ηmax _ hη hηmax hd
  have hgen' : b*factorPeriodicU₁ ω y+η^2*factorPeriodicU₂ ω y/2≤
      factorGaussianConstant Cd ηmax*factorPeriodicU ω y := by
    dsimp [factorGaussianConstant]
    nlinarith [factorPeriodicU_positive ω y]
  exact factorGaussianTest_generator_nonpositive _ _ _ _ _ b η _ ηmax
    (factorRiccati_positive _ ηmax l₀ t (factorGaussianConstant_positive Cd ηmax hCd) hl ht).le
    rfl hgen' hquad
end
end LSV
