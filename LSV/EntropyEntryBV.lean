import LSV.EntropyEntryAC
import Mathlib.Analysis.BoundedVariation

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- BV comparison retains the full monotone transform increment, including
all singular increases induced by downward entropy jumps. No AC assumption. -/
theorem entropy_entry_BV_of_corrected_antitone (H f : ℝ → ℝ) (a b c : ℝ)
    (hab : a < b) (hc : 0 < c)
    (hH : BoundedVariationOn H (uIcc a b))
    (hmono : AntitoneOn (fun t => H t-(∫ s in a..t, f s)) (Icc a b))
    (hf : IntervalIntegrable f volume a b) (hf0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ f t)
    (hineq : ∀ᵐ t, t ∈ Icc a b → deriv H t+c*Real.exp (2*H t) ≤ f t) :
    H b ≤ (∫ t in a..b, f t)-1/2*Real.log (2*c*(b-a)) := by
  let F := fun t => ∫ s in a..t, f s
  let Z := fun t => Real.exp ((-2)*(H t-F t))
  have ha : a ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact ⟨le_rfl,hab.le⟩
  have hZ : MonotoneOn Z (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have hm := hmono hx hy hxy
    change H y-F y ≤ H x-F x at hm
    change (-2)*(H x-F x) ≤ (-2)*(H y-F y)
    linarith
  have hderiv : ∀ᵐ t, t ∈ Icc a b → 2*c ≤ deriv Z t := by
    filter_upwards [hH.ae_differentiableAt_of_mem_uIcc,hf.ae_hasDerivAt_integral,hineq] with t hHt hFt ht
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
    have hF0 : 0 ≤ F t := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict htab.1
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hf0] with x hx
      intro hxt
      exact hx ⟨hxt.1,hxt.2.trans htab.2⟩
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
  rw [intervalIntegral.integral_const,smul_eq_mul] at hle
  have hEnd := hZ.intervalIntegral_deriv_mem_uIcc
  have hZab : Z a ≤ Z b := hZ (by simpa [uIcc_of_le hab.le] using (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩))
    (by simpa [uIcc_of_le hab.le] using (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)) hab.le
  rw [uIcc_of_le (sub_nonneg.mpr hZab)] at hEnd
  have hle : (b-a)*(2*c) ≤ Z b-Z a := hle.trans hEnd.2
  have hZpos : 0 < Z a := Real.exp_pos _
  have hbZ : 2*c*(b-a) ≤ Z b := by nlinarith
  have hpos : 0 < 2*c*(b-a) := by positivity
  have hlog := Real.log_le_log hpos hbZ
  dsimp only [Z] at hlog
  rw [Real.log_exp] at hlog
  change H b ≤ F b-1/2*Real.log (2*c*(b-a))
  linarith

end
end LSV
