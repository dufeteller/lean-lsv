import LSV.ScalarAveragingConsistency

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

def timeAverage (l r : ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := timeSliceIntegral l r F x/(r-l)

theorem timeAverage_smooth (l r : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (timeAverage l r F) :=
  (timeSliceIntegral_smooth l r F hF).div_const (r-l)

theorem timeAverage_derivative (l r : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    deriv (timeAverage l r F)=timeAverage l r (partialY F) :=
  funext (fun x => ((timeSliceIntegral_derivative l r F hF x).div_const (r-l)).deriv)

theorem timeAverage_second_derivative (l r : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    deriv (deriv (timeAverage l r F))=timeAverage l r (partialY (partialY F)) := by
  rw [timeAverage_derivative l r F hF,timeAverage_derivative l r (partialY F) (smooth_partialY _ hF)]

theorem timeAverage_abs_bound (l r B : ℝ) (hlr : l < r) (F : ℝ × ℝ → ℝ)
    (hF : Continuous F) (hb : ∀ t ∈ Icc l r, ∀ x, |F (t,x)| ≤ B) (x : ℝ) :
    |timeAverage l r F x| ≤ B := by
  have hh := compact_time_average_bounds l r (-B) B hlr (fun t => F (t,x))
    (hF.comp (continuous_id.prodMk continuous_const))
    (fun t ht => abs_le.mp (hb t ht x))
  exact abs_le.mpr hh

/-- Differentiate the ACTUAL scalar product, not an assumed quotient formula. -/
theorem smooth_product_first_derivative (A Q U : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hU : ContDiff ℝ ∞ U)
    (hprod : (fun x => A x*Q x)=U) (x : ℝ) :
    deriv A x*Q x+A x*deriv Q x=deriv U x := by
  have hd := ((hA.differentiable (by simp) x).hasDerivAt.mul
    (hQ.differentiable (by simp) x).hasDerivAt)
  change HasDerivAt (fun u => A u*Q u) (deriv A x*Q x+A x*deriv Q x) x at hd
  rw [hprod] at hd
  exact hd.unique (hU.differentiable (by simp) x).hasDerivAt

theorem smooth_product_second_derivative (A Q U : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hU : ContDiff ℝ ∞ U)
    (hprod : (fun x => A x*Q x)=U) (x : ℝ) :
    deriv (deriv A) x*Q x+2*deriv A x*deriv Q x+A x*deriv (deriv Q) x=deriv (deriv U) x := by
  have hAD : ContDiff ℝ ∞ (deriv A) := hA.deriv'
  have hQD : ContDiff ℝ ∞ (deriv Q) := hQ.deriv'
  have hUD : ContDiff ℝ ∞ (deriv U) := hU.deriv'
  have he : (fun x => deriv A x*Q x+A x*deriv Q x)=deriv U :=
    funext (smooth_product_first_derivative A Q U hA hQ hU hprod)
  have hd := (((hAD.differentiable (by simp) x).hasDerivAt.mul
    (hQ.differentiable (by simp) x).hasDerivAt).add
    ((hA.differentiable (by simp) x).hasDerivAt.mul
    (hQD.differentiable (by simp) x).hasDerivAt))
  change HasDerivAt (fun u => deriv A u*Q u+A u*deriv Q u)
    (deriv (deriv A) x*Q x+deriv A x*deriv Q x+(deriv A x*deriv Q x+A x*deriv (deriv Q) x)) x at hd
  rw [he] at hd
  have hh := hd.unique (hUD.differentiable (by simp) x).hasDerivAt
  simpa only [Pi.add_apply] using (by convert hh using 1 <;> ring)

/-- First quotient derivative bound from the actual product identity. -/
theorem smooth_quotient_first_bound (A Q U : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hU : ContDiff ℝ ∞ U)
    (hprod : (fun x => A x*Q x)=U)
    (c A0 Q1 U1 : ℝ) (hc : 0 < c) (hA0 : 0 ≤ A0) (hQ1 : 0 ≤ Q1)
    (hqb : ∀ x, c ≤ Q x) (hab : ∀ x, |A x| ≤ A0)
    (hQb : ∀ x, |deriv Q x| ≤ Q1) (hUb : ∀ x, |deriv U x| ≤ U1) (x : ℝ) :
    |deriv A x| ≤ (U1+A0*Q1)/c := by
  have hp := smooth_product_first_derivative A Q U hA hQ hU hprod x
  have he : deriv A x*Q x=deriv U x-A x*deriv Q x := by linarith
  have hs : |deriv A x| *Q x ≤ U1+A0*Q1 := by
    calc
      _ = |deriv A x*Q x| := by rw [abs_mul,abs_of_pos (hc.trans_le (hqb x))]
      _ = |deriv U x-A x*deriv Q x| := by rw [he]
      _ ≤ |deriv U x|+|A x*deriv Q x| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (deriv U x) 0 (A x*deriv Q x)
      _ ≤ U1+A0*Q1 := add_le_add (hUb x) (by
        rw [abs_mul]
        exact mul_le_mul (hab x) (hQb x) (abs_nonneg _) hA0)
  apply (le_div_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_left (hqb x) (abs_nonneg _)).trans hs

/-- Second quotient derivative bound, without estimating differences of
independently chosen versions of the coefficient. -/
theorem smooth_quotient_second_bound (A Q U : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hU : ContDiff ℝ ∞ U)
    (hprod : (fun x => A x*Q x)=U)
    (c A0 A1 Q1 Q2 U2 : ℝ) (hc : 0 < c)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hQ1 : 0 ≤ Q1)
    (hqb : ∀ x, c ≤ Q x) (hab : ∀ x, |A x| ≤ A0) (ha1 : ∀ x, |deriv A x| ≤ A1)
    (hQb1 : ∀ x, |deriv Q x| ≤ Q1) (hQb2 : ∀ x, |deriv (deriv Q) x| ≤ Q2)
    (hUb : ∀ x, |deriv (deriv U) x| ≤ U2) (x : ℝ) :
    |deriv (deriv A) x| ≤ (U2+2*A1*Q1+A0*Q2)/c := by
  have hp := smooth_product_second_derivative A Q U hA hQ hU hprod x
  have he : deriv (deriv A) x*Q x=deriv (deriv U) x-2*deriv A x*deriv Q x-A x*deriv (deriv Q) x := by linarith
  have hs : |deriv (deriv A) x| *Q x ≤ U2+2*A1*Q1+A0*Q2 := by
    calc
      _ = |deriv (deriv A) x*Q x| := by rw [abs_mul,abs_of_pos (hc.trans_le (hqb x))]
      _ = |deriv (deriv U) x-2*deriv A x*deriv Q x-A x*deriv (deriv Q) x| := by rw [he]
      _ ≤ |deriv (deriv U) x-2*deriv A x*deriv Q x|+|A x*deriv (deriv Q) x| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le (deriv (deriv U) x-2*deriv A x*deriv Q x) 0 (A x*deriv (deriv Q) x)
      _ ≤ |deriv (deriv U) x|+|2*deriv A x*deriv Q x|+|A x*deriv (deriv Q) x| := by
        apply add_le_add _ le_rfl
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (deriv (deriv U) x) 0 (2*deriv A x*deriv Q x)
      _ ≤ U2+2*A1*Q1+A0*Q2 := by
        apply add_le_add
        · apply add_le_add (hUb x)
          simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (ha1 x) (by norm_num : (0:ℝ)≤2))
            (hQb1 x) (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          exact mul_le_mul (hab x) (hQb2 x) (abs_nonneg _) hA0
  apply (le_div_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_left (hqb x) (abs_nonneg _)).trans hs

/-- Spatial derivatives of a smooth periodic scalar field inherit its period. -/
theorem partialY_spatial_periodic (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (L : ℝ)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) L) :
    ∀ t, Function.Periodic (fun x => partialY F (t,x)) L := by
  intro t
  exact derivative_periodic (fun x => F (t,x)) (fun x => partialY F (t,x)) L
    (hper t) (fun x => smooth_slice_derivative_y F hF t x)

namespace SmoothPeriodicScalarCurve

theorem scalar_flux_spatial_periodic (g : SmoothPeriodicScalarCurve) :
    ∀ t, Function.Periodic (fun x => g.a (t,x)*g.q (t,x)) g.initial.Lx := by
  intro t x
  change g.a (t,x+g.initial.Lx)*g.q (t,x+g.initial.Lx)=g.a (t,x)*g.q (t,x)
  rw [show g.a (t,x+g.initial.Lx)=g.a (t,x) from g.periodic_a t x,
    show g.q (t,x+g.initial.Lx)=g.q (t,x) from g.periodic_q t x]

/-- Uniform C2 bounds for every exact averaged coefficient. All constants
come from compact primitive scalar bounds, not from the joint solution or
from N. Smoothness is only the fixed-torus auxiliary stage. -/
theorem grid_price_uniform_derivative_bounds (g : SmoothPeriodicScalarCurve) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ N (hN : 0 < N) (i : Fin N) x,
        |(g.averagedCoeff N hN i).a x| ≤ C0 ∧
        |deriv (g.averagedCoeff N hN i).a x| ≤ C1 ∧
        |deriv (deriv (g.averagedCoeff N hN i).a) x| ≤ C2 := by
  let F : ℝ × ℝ → ℝ := fun w => g.a w*g.q w
  have hF : ContDiff ℝ ∞ F := g.smooth_a.mul g.smooth_q
  have hFp : ∀ t, Function.Periodic (fun x => F (t,x)) g.initial.Lx := g.scalar_flux_spatial_periodic
  obtain ⟨_,C0,_,hC0,hcoeff⟩ := g.grid_price_uniform_ellipticity
  obtain ⟨c,_,hc,_,hqb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx g.initial.hLx
    g.q g.smooth_q.continuous g.positive_q g.periodic_q
  have hq1s := smooth_partialY _ g.smooth_q
  have hq2s := smooth_partialY _ hq1s
  have hq1p := partialY_spatial_periodic _ g.smooth_q _ g.periodic_q
  have hq2p := partialY_spatial_periodic _ hq1s _ hq1p
  obtain ⟨Q1,hQ1,hqb1⟩ := periodic_cylinder_abs_bound g.T g.initial.Lx g.initial.hLx
    _ hq1s.continuous hq1p
  obtain ⟨Q2,hQ2,hqb2⟩ := periodic_cylinder_abs_bound g.T g.initial.Lx g.initial.hLx
    _ hq2s.continuous hq2p
  have hF1s := smooth_partialY _ hF
  have hF2s := smooth_partialY _ hF1s
  have hF1p := partialY_spatial_periodic _ hF _ hFp
  have hF2p := partialY_spatial_periodic _ hF1s _ hF1p
  obtain ⟨U1,hU1,hUb1⟩ := periodic_cylinder_abs_bound g.T g.initial.Lx g.initial.hLx
    _ hF1s.continuous hF1p
  obtain ⟨U2,hU2,hUb2⟩ := periodic_cylinder_abs_bound g.T g.initial.Lx g.initial.hLx
    _ hF2s.continuous hF2p
  let C1 := (U1+C0*Q1)/c
  let C2 := (U2+2*C1*Q1+C0*Q2)/c
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  refine ⟨C0,C1,C2,hC0.le,hC1,hC2,?_⟩
  intro N hN i
  let l := g.time N i.castSucc
  let r := g.time N i.succ
  let A := (g.averagedCoeff N hN i).a
  let Q := fun x => g.q (r,x)
  let U := timeAverage l r F
  have hlr : l < r := g.time_increasing N hN i
  have hrmem : r ∈ Icc 0 g.T := g.time_mem N hN i.succ
  have hA : ContDiff ℝ ∞ A := (g.averagedCoeff N hN i).sa
  have hQ : ContDiff ℝ ∞ Q := g.smooth_q.comp (contDiff_const.prodMk contDiff_id)
  have hU : ContDiff ℝ ∞ U := timeAverage_smooth l r F hF
  have hprod : (fun x => A x*Q x)=U := averagedPrice_flux l r g.a g.q (g.positive_q r hrmem)
  have hqc : ∀ x, c ≤ Q x := fun x => (hqb r hrmem x).1
  have hAb : ∀ x, |A x| ≤ C0 := fun x => by
    rw [abs_of_pos ((g.averagedCoeff N hN i).pa x)]
    exact (hcoeff N hN i x).2
  have hQd : deriv Q=(fun x => partialY g.q (r,x)) :=
    funext (fun x => (smooth_slice_derivative_y _ g.smooth_q r x).deriv)
  have hQdd : deriv (deriv Q)=(fun x => partialY (partialY g.q) (r,x)) := by
    rw [hQd]
    exact funext (fun x => (smooth_slice_derivative_y _ hq1s r x).deriv)
  have hQb1 : ∀ x, |deriv Q x| ≤ Q1 := by rw [hQd]; exact hqb1 r hrmem
  have hQb2 : ∀ x, |deriv (deriv Q) x| ≤ Q2 := by rw [hQdd]; exact hqb2 r hrmem
  have htime (s : ℝ) (hs : s ∈ Icc l r) : s ∈ Icc 0 g.T :=
    ⟨(g.time_mem N hN i.castSucc).1.trans hs.1,hs.2.trans hrmem.2⟩
  have hUb1' : ∀ x, |deriv U x| ≤ U1 := by
    change ∀ x, |deriv (timeAverage l r F) x| ≤ U1
    rw [timeAverage_derivative l r F hF]
    exact timeAverage_abs_bound l r U1 hlr _ hF1s.continuous (fun s hs => hUb1 s (htime s hs))
  have hUb2' : ∀ x, |deriv (deriv U) x| ≤ U2 := by
    change ∀ x, |deriv (deriv (timeAverage l r F)) x| ≤ U2
    rw [timeAverage_second_derivative l r F hF]
    exact timeAverage_abs_bound l r U2 hlr _ hF2s.continuous (fun s hs => hUb2 s (htime s hs))
  have hA1 : ∀ x, |deriv A x| ≤ C1 :=
    smooth_quotient_first_bound A Q U hA hQ hU hprod c C0 Q1 U1 hc hC0.le hQ1 hqc hAb hQb1 hUb1'
  intro x
  exact ⟨hAb x,hA1 x,
    smooth_quotient_second_bound A Q U hA hQ hU hprod c C0 C1 Q1 Q2 U2 hc hC0.le hC1 hQ1
      hqc hAb hA1 hQb1 hQb2 hUb2' x⟩
end SmoothPeriodicScalarCurve
end
end LSV
