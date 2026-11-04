import LSV.SpaceTimeCoefficientPeriodization

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem cutCoefficientSpace_abs_le (n : ℕ) (f : CoefficientSpace → ℝ) (z : CoefficientSpace) :
    |cutCoefficientSpace n f z| ≤ |f z| := by
  have hx : 0 ≤ coefficientFactorCutoff n z.2.1 := (coefficientFactorCutoff n).nonneg
  have hy : 0 ≤ coefficientFactorCutoff n z.2.2 := (coefficientFactorCutoff n).nonneg
  have hxy : coefficientFactorCutoff n z.2.1*coefficientFactorCutoff n z.2.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (coefficientFactorCutoff n).le_one hx).trans
      (by simpa only [mul_one] using (coefficientFactorCutoff n).le_one (x:=z.2.1))
  change |(coefficientFactorCutoff n z.2.1*coefficientFactorCutoff n z.2.2)*f z| ≤ |f z|
  rw [abs_mul,abs_of_nonneg (mul_nonneg hx hy)]
  exact mul_le_of_le_one_left (abs_nonneg _) hxy

theorem periodicSpaceTimeCoefficient_bounded (f : CoefficientSpace → ℝ) (hm : Measurable f)
    (B : ℝ) (hb : ∀ z, |f z| ≤ B) (n : ℕ) (z : CoefficientSpace) :
    |periodicSpaceTimeCoefficient n f z| ≤ B := by
  obtain ⟨x,y,hx,hy,-,he⟩ := periodicSpaceTimeCoefficient_centered n f z
  rw [he,periodicSpaceTimeCoefficient_centered_value n f (z.1,(x,y)) hx hy]
  exact (cutCoefficientSpace_abs_le n _ _).trans (coefficientSpaceMollify_bounded n f hm B hb _)

theorem periodicSpaceTimeCoefficient_growth (f : CoefficientSpace → ℝ) (hm : Measurable f)
    (hg : CoefficientSubGaussianGrowth f) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |periodicSpaceTimeCoefficient n f z| ≤ C*Real.exp (e*z.2.2^2) := by
  intro e he
  obtain ⟨C,hC,hb⟩ := coefficientSpaceMollify_growth f hm hg e he
  refine ⟨C,hC,?_⟩
  intro n z
  obtain ⟨x,y,hx,hy,hyz,heq⟩ := periodicSpaceTimeCoefficient_centered n f z
  rw [heq,periodicSpaceTimeCoefficient_centered_value n f (z.1,(x,y)) hx hy]
  apply ((cutCoefficientSpace_abs_le n _ _).trans (hb n _)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hsq : y^2 ≤ z.2.2^2 := by nlinarith [sq_abs y,sq_abs z.2.2,abs_nonneg y,abs_nonneg z.2.2]
  exact mul_le_mul_of_nonneg_left hsq he.le

theorem periodicSpaceTimeCoefficient_subquadratic (f : CoefficientSpace → ℝ) (hm : Measurable f)
    (hg : CoefficientSubquadraticGrowth f) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |periodicSpaceTimeCoefficient n f z| ≤ C+e*z.2.2^2 := by
  intro e he
  obtain ⟨C,hC,hb⟩ := coefficientSpaceMollify_subquadratic f hm hg e he
  refine ⟨C,hC,?_⟩
  intro n z
  obtain ⟨x,y,hx,hy,hyz,heq⟩ := periodicSpaceTimeCoefficient_centered n f z
  rw [heq,periodicSpaceTimeCoefficient_centered_value n f (z.1,(x,y)) hx hy]
  apply ((cutCoefficientSpace_abs_le n _ _).trans (hb n _)).trans
  have hsq : y^2 ≤ z.2.2^2 := by nlinarith [sq_abs y,sq_abs z.2.2,abs_nonneg y,abs_nonneg z.2.2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq he.le)

/-- The spatial product rule for the actual cutoff, not an assumed
formula for the approximated coefficient's derivative. -/
theorem cutCoefficientSpace_derivative (n : ℕ) (f : CoefficientSpace → ℝ)
    (hf : ContDiff ℝ ∞ f) (z v : CoefficientSpace) :
    fderiv ℝ (cutCoefficientSpace n f) z v =
      (deriv (coefficientFactorCutoff n) z.2.1*v.2.1*coefficientFactorCutoff n z.2.2+
        coefficientFactorCutoff n z.2.1*(deriv (coefficientFactorCutoff n) z.2.2*v.2.2))*f z+
      coefficientFactorCutoff n z.2.1*coefficientFactorCutoff n z.2.2*fderiv ℝ f z v := by
  have hχ : ContDiff ℝ ∞ (coefficientFactorCutoff n) := (coefficientFactorCutoff n).contDiff
  have hx := (hχ.differentiable (by simp) z.2.1).hasDerivAt.comp_hasFDerivAt z
    coefficientPriceCoordinate.hasFDerivAt
  have hy := (hχ.differentiable (by simp) z.2.2).hasDerivAt.comp_hasFDerivAt z
    coefficientFactorCoordinate.hasFDerivAt
  have hd := (hx.mul hy).mul (hf.differentiable (by simp) z).hasFDerivAt
  have hh := congrArg (fun A : CoefficientSpace →L[ℝ] ℝ => A v) hd.fderiv
  change fderiv ℝ (cutCoefficientSpace n f) z v = _ at hh
  rw [hh]
  simp [Function.comp_def,coefficientPriceCoordinate,coefficientFactorCoordinate,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  <;> ring

theorem periodicSpaceTimeCoefficient_derivative (n : ℕ) (f D : CoefficientSpace → ℝ)
    (v : CoefficientSpace) (hw : HasWeakCoefficientDerivative f D v)
    (z : CoefficientSpace) (hx : |z.2.1| ≤ driftTorusRadius n) (hy : |z.2.2| ≤ driftTorusRadius n) :
    fderiv ℝ (periodicSpaceTimeCoefficient n f) z v =
      (deriv (coefficientFactorCutoff n) z.2.1*v.2.1*coefficientFactorCutoff n z.2.2+
        coefficientFactorCutoff n z.2.1*(deriv (coefficientFactorCutoff n) z.2.2*v.2.2))*
          coefficientSpaceMollify n f z+
      coefficientFactorCutoff n z.2.1*coefficientFactorCutoff n z.2.2*coefficientSpaceMollify n D z := by
  rw [(periodicSpaceTimeCoefficient_eventuallyEq n f z hx hy).fderiv_eq]
  rw [cutCoefficientSpace_derivative n _ (coefficientSpaceMollify_smooth n f hw.1),
    coefficientSpaceMollify_weak_derivative f D v hw]

theorem periodicSpaceTimeCoefficient_derivative_ae_tendsto (f D : CoefficientSpace → ℝ)
    (v : CoefficientSpace) (hw : HasWeakCoefficientDerivative f D v) :
    ∀ᵐ z ∂volume, Tendsto (fun n => fderiv ℝ (periodicSpaceTimeCoefficient n f) z v)
      atTop (𝓝 (D z)) := by
  filter_upwards [coefficientSpaceMollify_ae_tendsto D hw.2.1] with z hz
  apply hz.congr'
  have hn : ∀ᶠ n : ℕ in atTop, max |z.2.1| |z.2.2| ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hn] with n hn
  have hx : |z.2.1| ≤ (n:ℝ) := (le_max_left _ _).trans hn
  have hy : |z.2.2| ≤ (n:ℝ) := (le_max_right _ _).trans hn
  have hR : (n:ℝ) ≤ driftTorusRadius n := by unfold driftTorusRadius; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [periodicSpaceTimeCoefficient_derivative n f D v hw z (hx.trans hR) (hy.trans hR)]
  have hcut (s : ℝ) (hs : |s| ≤ (n:ℝ)) :
      coefficientFactorCutoff n s=1 ∧ deriv (coefficientFactorCutoff n) s=0 := by
    have hh := (coefficientFactorCutoff n).eventuallyEq_one_of_mem_ball (x:=s) (by
      simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff]
      linarith)
    exact ⟨hh.eq_of_nhds,by simpa only [Pi.one_def,deriv_const] using hh.deriv_eq⟩
  simp only [(hcut _ hx).1,(hcut _ hx).2,(hcut _ hy).1,(hcut _ hy).2,
    zero_mul,mul_zero,zero_add,one_mul]

end
end LSV
