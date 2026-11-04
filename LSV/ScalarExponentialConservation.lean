import LSV.ScalarBoundedTestEquation
import LSV.ScalarGaussianExponentialMoment

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarCutoffExp_integral_tendsto (μ : ProbabilityMeasure ℝ)
    (hi : Integrable Real.exp (μ:Measure ℝ)) :
    Tendsto (fun n=>∫x,scalarCutoffTest n Real.exp x ∂(μ:Measure ℝ)) atTop
      (𝓝 (∫x,Real.exp x ∂(μ:Measure ℝ))) := by
  apply tendsto_integral_of_dominated_convergence Real.exp
    (fun n=>(scalarCutoffTest_smooth_compact n Real.exp Real.contDiff_exp).1.continuous.aestronglyMeasurable)
    hi _ (ae_of_all _ (fun x=>(scalarCutoffTest_jet_tendsto Real.exp x).1))
  intro n
  exact ae_of_all _ (fun x=>by
    change ‖coefficientFactorCutoff n x*Real.exp x‖≤Real.exp x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (coefficientFactorCutoff n).nonneg (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (coefficientFactorCutoff n).le_one)

/-- Exact cancellation of the exponential price generator leaves only
the derivatives of the spatial cutoff. -/
theorem scalarCutoffExp_generator_identity (n : ℕ) (x : ℝ) :
    deriv (deriv (scalarCutoffTest n Real.exp)) x-deriv (scalarCutoffTest n Real.exp) x=
      (deriv (deriv (coefficientFactorCutoff n)) x+deriv (coefficientFactorCutoff n) x)*Real.exp x := by
  rw [scalarCutoffTest_second_deriv n Real.exp Real.contDiff_exp,
    scalarCutoffTest_deriv n Real.exp Real.contDiff_exp]
  simp only [Real.deriv_exp]
  ring

/-- Extension to the unbounded exponential test under a derived uniform
first exponential moment. This intermediate lemma adds no higher moment. -/
theorem scalar_exponential_conservation
    (q : ℝ→ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ×ℝ→ℝ) (ha : Measurable a) (T A C : ℝ) (hA : 0≤A) (hC : 0≤C)
    (hab : ∀t∈Icc 0 T,∀x,|a (t,x)|≤A)
    (hi : ∀t∈Icc 0 T,Integrable Real.exp (q t:Measure ℝ))
    (hm : ∀t∈Icc 0 T,(∫x,Real.exp x ∂(q t:Measure ℝ))≤C)
    (heq : ∀ f : ℝ→ℝ,ContDiff ℝ ∞ f→HasCompactSupport f→∀t∈Icc 0 T,
      (∫x,f x ∂(q t:Measure ℝ))=(∫x,f x ∂(q 0:Measure ℝ))+
        ∫s in 0..t,∫x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s:Measure ℝ)) :
    ∀t∈Icc 0 T,(∫x,Real.exp x ∂(q t:Measure ℝ))=(∫x,Real.exp x ∂(q 0:Measure ℝ)) := by
  intro t ht
  obtain ⟨B₁,B₂,hB₁,hB₂,hjet⟩:=scalarTightnessCutoff_derivative_budgets
  let e : ℕ→ℝ:=fun n=>A/2*(B₂/((n:ℝ)+1)^2+B₁/((n:ℝ)+1))
  have hen (n : ℕ) : 0≤e n:=by dsimp [e]; positivity
  have hbound (n : ℕ) (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) :
      ‖a (s,x)/2*(deriv (deriv (scalarCutoffTest n Real.exp)) x-
        deriv (scalarCutoffTest n Real.exp) x)‖≤e n*Real.exp x := by
    rw [scalarCutoffExp_generator_identity,norm_mul,norm_div,Real.norm_eq_abs,
      show ‖(2:ℝ)‖=2 by norm_num,norm_mul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hd:=hjet n x
    change |deriv (coefficientFactorCutoff n) x|≤_ ∧
      |deriv (deriv (coefficientFactorCutoff n)) x|≤_ at hd
    have hb : |deriv (deriv (coefficientFactorCutoff n)) x+deriv (coefficientFactorCutoff n) x|≤
        B₂/((n:ℝ)+1)^2+B₁/((n:ℝ)+1) :=
      (abs_add_le _ _).trans (add_le_add hd.2 hd.1)
    dsimp [e]
    have hh:=mul_le_mul (div_le_div_of_nonneg_right (hab s hs x) (by norm_num : (0:ℝ)≤2)) hb
      (abs_nonneg _) (div_nonneg hA (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right hh (Real.exp_pos x).le]
  have hg (n : ℕ) (s : ℝ) (hs : s∈Icc 0 T) :
      ‖∫x,a (s,x)/2*(deriv (deriv (scalarCutoffTest n Real.exp)) x-
        deriv (scalarCutoffTest n Real.exp) x) ∂(q s:Measure ℝ)‖≤e n*C := by
    have hh:=norm_integral_le_of_norm_le (hi s hs |>.const_mul (e n))
      (ae_of_all _ (hbound n s hs))
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hm s hs) (hen n))
  have htime : Tendsto (fun n=>∫s in 0..t,∫x,a (s,x)/2*
      (deriv (deriv (scalarCutoffTest n Real.exp)) x-deriv (scalarCutoffTest n Real.exp) x)
      ∂(q s:Measure ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (a:=fun n=>scalarCutoffTimeCost A t B₁ B₂ n*C)
    · intro n
      rw [intervalIntegral.integral_of_le ht.1]
      have hh:=norm_integral_le_of_norm_le_const (μ:=volume.restrict (Ioc 0 t))
        (C:=e n*C) (ae_restrict_of_forall_mem measurableSet_Ioc
          (fun s hs=>hg n s ⟨hs.1.le,hs.2.trans ht.2⟩))
      simpa [Real.volume_Ioc,ENNReal.toReal_ofReal ht.1,sub_zero,max_eq_left ht.1,scalarCutoffTimeCost,e,mul_assoc,mul_comm,mul_left_comm] using hh
    · simpa using (scalarCutoffTimeCost_tendsto A t B₁ B₂).mul_const C
  have hl:=scalarCutoffExp_integral_tendsto (q t) (hi t ht)
  have hr:=(scalarCutoffExp_integral_tendsto (q 0) (hi 0 ⟨le_rfl,ht.1.trans ht.2⟩)).add htime
  simp only [add_zero] at hr
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Eventually.of_forall (fun n=>(heq (scalarCutoffTest n Real.exp)
    (scalarCutoffTest_smooth_compact n Real.exp Real.contDiff_exp).1
    (scalarCutoffTest_smooth_compact n Real.exp Real.contDiff_exp).2 t ht).symm)

end
end LSV
