import LSV.AbsolutelyContinuousExp

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Exponential entropy comparison with a genuinely L1 forcing. This is the
absolutely-continuous comparison stage, not yet the BV/downward-jump extension. -/
theorem entropy_entry_absolutelyContinuous (H f : ℝ → ℝ) (a b c : ℝ)
    (hab : a < b) (hc : 0 < c)
    (hH : AbsolutelyContinuousOnInterval H a b)
    (hf : IntervalIntegrable f volume a b) (hf0 : ∀ᵐ t, 0 ≤ f t)
    (hineq : ∀ᵐ t, t ∈ Icc a b → deriv H t+c*Real.exp (2*H t) ≤ f t) :
    H b ≤ (∫ t in a..b, f t)-1/2*Real.log (2*c*(b-a)) := by
  let F := fun t => ∫ s in a..t, f s
  let Z := fun t => Real.exp ((-2)*(H t-F t))
  have ha : a ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact ⟨le_rfl,hab.le⟩
  have hF : AbsolutelyContinuousOnInterval F a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral ha
  have hZ : AbsolutelyContinuousOnInterval Z a b := absolutelyContinuous_exp ((hH.sub hF).const_mul (-2))
  have hderiv : ∀ᵐ t, t ∈ Icc a b → 2*c ≤ deriv Z t := by
    filter_upwards [hH.ae_differentiableAt,hf.ae_hasDerivAt_integral,hineq] with t hHt hFt ht
    intro htab
    have htu : t ∈ uIcc a b := by simpa [uIcc_of_le hab.le] using htab
    have hdH := (hHt htu).hasDerivAt
    have hdF : HasDerivAt F (f t) t := hFt htu a ha
    have hdZ : HasDerivAt Z (Real.exp ((-2)*(H t-F t))*((-2)*(deriv H t-f t))) t := by
      convert ((hdH.sub hdF).const_mul (-2)).exp using 1 <;> ring
    have hZ0 : 0 ≤ Z t := (Real.exp_pos _).le
    have hx : Real.exp (2*H t)*Z t=Real.exp (2*F t) := by
      dsimp only [Z]
      rw [← Real.exp_add]
      congr 1
      ring
    have hF0 : 0 ≤ F t := intervalIntegral.integral_nonneg_of_ae htab.1 hf0
    have hexp : 1 ≤ Real.exp (2*F t) := Real.one_le_exp (by linarith)
    have hh := mul_le_mul_of_nonneg_left (ht htab) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hZ0)
    rw [hdZ.deriv]
    change 2*c ≤ Z t*((-2)*(deriv H t-f t))
    have hprod : 2*c*(Real.exp (2*H t)*Z t) ≤ Z t*((-2)*(deriv H t-f t)) := by nlinarith [hh]
    rw [hx] at hprod
    nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2*c)]
  have hle : (∫ t in a..b, (2*c:ℝ)) ≤ ∫ t in a..b, deriv Z t := by
    apply intervalIntegral.integral_mono_ae_restrict hab.le (intervalIntegrable_const) hZ.intervalIntegrable_deriv
    exact (ae_restrict_iff' measurableSet_Icc).mpr hderiv
  rw [intervalIntegral.integral_const,hZ.integral_deriv_eq_sub,smul_eq_mul] at hle
  have hZpos : 0 < Z a := Real.exp_pos _
  have hbZ : 2*c*(b-a) ≤ Z b := by nlinarith
  have hpos : 0 < 2*c*(b-a) := by positivity
  have hlog := Real.log_le_log hpos hbZ
  dsimp only [Z] at hlog
  rw [Real.log_exp] at hlog
  change H b ≤ F b-1/2*Real.log (2*c*(b-a))
  linarith

/-- The book's coercivity exp(2H)<=Q*A turns the energy inequality into
entropy entry, without any bound on the starting entropy. AC stage only. -/
theorem entropy_entry_from_energy_AC (H A f : ℝ → ℝ) (a b c Q : ℝ)
    (hab : a < b) (hc : 0 < c) (hQ : 0 < Q)
    (hH : AbsolutelyContinuousOnInterval H a b)
    (hf : IntervalIntegrable f volume a b) (hf0 : ∀ᵐ t, 0 ≤ f t)
    (henergy : ∀ᵐ t, t ∈ Icc a b → deriv H t+c*A t ≤ f t)
    (hcoercive : ∀ᵐ t, t ∈ Icc a b → Real.exp (2*H t) ≤ Q*A t) :
    H b ≤ (∫ t in a..b, f t)-1/2*Real.log (2*(c/Q)*(b-a)) := by
  apply entropy_entry_absolutelyContinuous H f a b (c/Q) hab (div_pos hc hQ) hH hf hf0
  filter_upwards [henergy,hcoercive] with t he hc0
  intro ht
  have hb := mul_le_mul_of_nonneg_left (hc0 ht) (div_nonneg hc.le hQ.le)
  have heq : (c/Q)*(Q*A t)=c*A t := by field_simp
  rw [heq] at hb
  linarith [he ht]

/-- Integrating the actual AC energy inequality gives the dissipation
bound. The source needs only interval integrability. -/
theorem entropy_energy_integral_AC (H A f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hH : AbsolutelyContinuousOnInterval H a b)
    (hA : IntervalIntegrable A volume a b) (hf : IntervalIntegrable f volume a b)
    (henergy : ∀ᵐ t, t ∈ Icc a b → deriv H t+c*A t ≤ f t) :
    H b-H a+c*(∫ t in a..b, A t) ≤ ∫ t in a..b, f t := by
  have hh : (∫ t in a..b, deriv H t+c*A t) ≤ ∫ t in a..b, f t := by
    apply intervalIntegral.integral_mono_ae_restrict hab
      (hH.intervalIntegrable_deriv.add (hA.const_mul c)) hf
    exact (ae_restrict_iff' measurableSet_Icc).mpr henergy
  rw [intervalIntegral.integral_add hH.intervalIntegrable_deriv (hA.const_mul c),
    hH.integral_deriv_eq_sub,intervalIntegral.integral_const_mul] at hh
  exact hh
end
end LSV
