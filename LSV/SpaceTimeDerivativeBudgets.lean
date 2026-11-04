import LSV.SpaceTimeCoefficientEstimates

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem coefficient_spatial_cutoff_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (z v : CoefficientSpace),
      |deriv (coefficientFactorCutoff n) z.2.1*v.2.1*coefficientFactorCutoff n z.2.2+
        coefficientFactorCutoff n z.2.1*(deriv (coefficientFactorCutoff n) z.2.2*v.2.2)| ≤
      C*(|v.2.1|+|v.2.2|) := by
  obtain ⟨C,hC,hb⟩ := coefficientFactorCutoff_uniform_derivative_bound
  refine ⟨C,hC,?_⟩
  intro n z v
  have hχ (s : ℝ) : |coefficientFactorCutoff n s| ≤ 1 := by
    rw [abs_of_nonneg (coefficientFactorCutoff n).nonneg]
    exact (coefficientFactorCutoff n).le_one
  have h1 : |deriv (coefficientFactorCutoff n) z.2.1*v.2.1*coefficientFactorCutoff n z.2.2| ≤ C*|v.2.1| := by
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hb n z.2.1) (abs_nonneg _))
      (hχ z.2.2) (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))).trans (by simp)
  have h2 : |coefficientFactorCutoff n z.2.1*(deriv (coefficientFactorCutoff n) z.2.2*v.2.2)| ≤ C*|v.2.2| := by
    simp only [abs_mul]
    exact (mul_le_mul (hχ z.2.1) (mul_le_mul_of_nonneg_right (hb n z.2.2) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans (by simp)
  exact (abs_add_le _ _).trans (by nlinarith)

/-- A common centered-cell derivative budget derived from G0 of the
coefficient and its specified weak derivative. -/
theorem periodicSpaceTimeCoefficient_derivative_budget (f D : CoefficientSpace → ℝ)
    (hm : Measurable f) (hg : CoefficientSubGaussianGrowth f)
    (v : CoefficientSpace) (hw : HasWeakCoefficientDerivative f D v) (hDm : Measurable D)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume, |D z| ≤ C*Real.exp (e*z.2.2^2)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |z.2.1| ≤ driftTorusRadius n → |z.2.2| ≤ driftTorusRadius n →
      |fderiv ℝ (periodicSpaceTimeCoefficient n f) z v| ≤ C*Real.exp (e*z.2.2^2) := by
  intro e he
  obtain ⟨Cχ,hCχ,hcut⟩ := coefficient_spatial_cutoff_derivative_bound
  obtain ⟨Cf,hCf,hbf⟩ := coefficientSpaceMollify_growth f hm hg e he
  obtain ⟨CD,hCD,hbD⟩ := (coefficientSpaceMollify_ae_growth D hDm hgD).2 e he
  let A := Cχ*(|v.2.1|+|v.2.2|)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*Cf+CD,by positivity,?_⟩
  intro n z hx hy
  rw [periodicSpaceTimeCoefficient_derivative n f D v hw z hx hy]
  have hχ (s : ℝ) : |coefficientFactorCutoff n s| ≤ 1 := by
    rw [abs_of_nonneg (coefficientFactorCutoff n).nonneg]
    exact (coefficientFactorCutoff n).le_one
  have h1 := mul_le_mul (hcut n z v) (hbf n z) (abs_nonneg _) hA
  have h2 : |coefficientFactorCutoff n z.2.1*coefficientFactorCutoff n z.2.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hχ z.2.1) (hχ z.2.2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 := mul_le_mul h2 (hbD n z) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have ht := abs_add_le
    ((deriv (coefficientFactorCutoff n) z.2.1*v.2.1*coefficientFactorCutoff n z.2.2+
      coefficientFactorCutoff n z.2.1*(deriv (coefficientFactorCutoff n) z.2.2*v.2.2))*coefficientSpaceMollify n f z)
    (coefficientFactorCutoff n z.2.1*coefficientFactorCutoff n z.2.2*coefficientSpaceMollify n D z)
  rw [abs_mul,abs_mul] at ht
  nlinarith

/-- Derivatives of a smooth periodic function are periodic as well. The
direction v need not coincide with the translation direction. -/
theorem smooth_periodic_directional_derivative (f : CoefficientSpace → ℝ)
    (hf : ContDiff ℝ ∞ f) (w : CoefficientSpace) (hp : ∀ z, f (z+w)=f z)
    (z v : CoefficientSpace) : fderiv ℝ f (z+w) v=fderiv ℝ f z v := by
  have hd := (hf.differentiable (by simp) (z+w)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const w)
  have he : (fun u => f (u+w))=f := funext hp
  have hh := congrArg (fun A : CoefficientSpace →L[ℝ] ℝ => A v) hd.fderiv
  simpa only [Function.comp_def,id_eq,he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using hh.symm

theorem periodicSpaceTimeCoefficient_derivative_global_budget (f D : CoefficientSpace → ℝ)
    (hm : Measurable f) (hg : CoefficientSubGaussianGrowth f)
    (v : CoefficientSpace) (hw : HasWeakCoefficientDerivative f D v) (hDm : Measurable D)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume, |D z| ≤ C*Real.exp (e*z.2.2^2)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |fderiv ℝ (periodicSpaceTimeCoefficient n f) z v| ≤ C*Real.exp (e*z.2.2^2) := by
  intro e he
  obtain ⟨C,hC,hb⟩ := periodicSpaceTimeCoefficient_derivative_budget f D hm hg v hw hDm hgD e he
  refine ⟨C,hC,?_⟩
  intro n z
  let F := periodicSpaceTimeCoefficient n f
  have hs : ContDiff ℝ ∞ F := periodicSpaceTimeCoefficient_smooth n f hw.1
  have hpx : ∀ u, F (u+(2*driftTorusRadius n) • coefficientPriceDirection)=F u := by
    intro u
    simpa [F,coefficientPriceDirection,Prod.add_def,Prod.smul_mk,smul_eq_mul] using
      periodicSpaceTimeCoefficient_periodic_x n f u.1 u.2.2 u.2.1
  have hpy : ∀ u, F (u+(2*driftTorusRadius n) • coefficientFactorDirection)=F u := by
    intro u
    simpa [F,coefficientFactorDirection,Prod.add_def,Prod.smul_mk,smul_eq_mul] using
      periodicSpaceTimeCoefficient_periodic_y n f u.1 u.2.1 u.2.2
  have hdpx (t y : ℝ) : Function.Periodic (fun x => fderiv ℝ F (t,(x,y)) v) (2*driftTorusRadius n) := by
    intro x
    simpa [coefficientPriceDirection,Prod.smul_mk,smul_eq_mul] using
      smooth_periodic_directional_derivative F hs _ hpx (t,(x,y)) v
  have hdpy (t x : ℝ) : Function.Periodic (fun y => fderiv ℝ F (t,(x,y)) v) (2*driftTorusRadius n) := by
    intro y
    simpa [coefficientFactorDirection,Prod.smul_mk,smul_eq_mul] using
      smooth_periodic_directional_derivative F hs _ hpy (t,(x,y)) v
  obtain ⟨x,hx,-,hxe⟩ := periodic_value_centered _ (driftTorusRadius_pos n) _ (hdpx z.1 z.2.2) z.2.1
  obtain ⟨y,hy,hyz,hye⟩ := periodic_value_centered _ (driftTorusRadius_pos n) _ (hdpy z.1 x) z.2.2
  change |fderiv ℝ F z v| ≤ C*Real.exp (e*z.2.2^2)
  rw [hxe,hye]
  apply (hb n (z.1,(x,y)) hx hy).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hsq : y^2 ≤ z.2.2^2 := by nlinarith [sq_abs y,sq_abs z.2.2,abs_nonneg y,abs_nonneg z.2.2]
  exact mul_le_mul_of_nonneg_left hsq he.le

end
end LSV
