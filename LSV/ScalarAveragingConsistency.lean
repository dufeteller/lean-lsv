import LSV.ScalarAveragedBounds

open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LSV
noncomputable section

/-- Uniform cylinder bounds for a periodic continuous field, derived by
compactness; this applies also to actual time derivatives of smooth fluxes. -/
theorem periodic_cylinder_abs_bound (T L : ℝ) (hL : 0 < L)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x, |F (t,x)| ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF.continuousOn : ContinuousOn F (Icc 0 T ×ˢ Icc 0 L))
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro t ht x
  let x0 := toIcoMod hL 0 x
  have hx0 : x0 ∈ Icc 0 L := ⟨left_le_toIcoMod hL 0 x,
    by simpa using (toIcoMod_lt_right hL 0 x).le⟩
  have he : F (t,x)=F (t,x0) := ((hper t).sub_zsmul_eq (toIcoDiv hL 0 x)).symm
  rw [he]
  exact (hB (t,x0) ⟨ht,hx0⟩).trans (le_abs_self B)

theorem partialX_spatial_periodic (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (L : ℝ)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) L) :
    ∀ t, Function.Periodic (fun x => partialX F (t,x)) L := by
  intro t x
  have he : (fun s => F (s,x+L))=(fun s => F (s,x)) := funext (fun s => hper s x)
  have hd := smooth_slice_derivative_x F hF t (x+L)
  rw [he] at hd
  exact hd.unique (smooth_slice_derivative_x F hF t x)

/-- Oscillation of the smooth scalar flux controls the exact coefficient
error. This is a consistency estimate for a fixed smooth torus, not an
error rate for the final calibration algorithm. -/
theorem averagedPrice_error_bound (l r δ : ℝ) (hlr : l < r)
    (a q : ℝ × ℝ → ℝ) (ha : Continuous a) (hq : Continuous q)
    (hqe : ∀ x, 0 < q (r,x))
    (hosc : ∀ t ∈ Icc l r, ∀ x, |a (t,x)*q (t,x)-a (r,x)*q (r,x)| ≤ δ) (x : ℝ) :
    |averagedPrice l r a q x-a (r,x)| ≤ δ/q (r,x) := by
  have hf : Continuous (fun t => a (t,x)*q (t,x)) :=
    (ha.mul hq).comp (continuous_id.prodMk continuous_const)
  have hb : ∀ t ∈ Icc l r,
      a (r,x)*q (r,x)-δ ≤ a (t,x)*q (t,x) ∧
      a (t,x)*q (t,x) ≤ a (r,x)*q (r,x)+δ := by
    intro t ht
    have hh := abs_le.mp (hosc t ht x)
    constructor <;> linarith
  obtain ⟨hl,hu⟩ := compact_time_average_bounds l r _ _ hlr _ hf hb
  have hmean : |(∫ t in Icc l r, a (t,x)*q (t,x))/(r-l)-a (r,x)*q (r,x)| ≤ δ :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have he : averagedPrice l r a q x-a (r,x) =
      ((∫ t in Icc l r, a (t,x)*q (t,x))/(r-l)-a (r,x)*q (r,x))/q (r,x) := by
    dsimp [averagedPrice,timeSliceIntegral]
    field_simp [ne_of_gt (sub_pos.mpr hlr),ne_of_gt (hqe x)]
    <;> ring
  rw [he,abs_div,abs_of_pos (hqe x)]
  exact div_le_div_of_nonneg_right hmean (hqe x).le

namespace SmoothPeriodicScalarCurve

/-- The smooth scalar flux aq and its time derivative have spatial period. -/
theorem flux_time_derivative_periodic (g : SmoothPeriodicScalarCurve) :
    ∀ t, Function.Periodic (fun x => partialX (fun w => g.a w*g.q w) (t,x)) g.initial.Lx := by
  apply partialX_spatial_periodic _ (g.smooth_a.mul g.smooth_q)
  intro t x
  change g.a (t,x+g.initial.Lx)*g.q (t,x+g.initial.Lx)=g.a (t,x)*g.q (t,x)
  rw [show g.a (t,x+g.initial.Lx)=g.a (t,x) from g.periodic_a t x,
    show g.q (t,x+g.initial.Lx)=g.q (t,x) from g.periodic_q t x]

/-- Uniform consistency of the actual time-averaged coefficients as the
grid is refined. The constant is DERIVED from compact scalar bounds, and
is independent of N, the step index, and the joint Fourier density. -/
theorem grid_price_uniform_consistency (g : SmoothPeriodicScalarCurve) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (hN : 0 < N) (i : Fin N) x,
      |(g.averagedCoeff N hN i).a x-g.a (g.time N i.succ,x)| ≤ C*g.tau N := by
  obtain ⟨qLo,qHi,hqLo,_,hqb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx g.initial.hLx
    g.q g.smooth_q.continuous g.positive_q g.periodic_q
  obtain ⟨B,hB,hder⟩ := periodic_cylinder_abs_bound g.T g.initial.Lx g.initial.hLx
    (partialX (fun w => g.a w*g.q w)) (smooth_partialX _ (g.smooth_a.mul g.smooth_q)).continuous
    g.flux_time_derivative_periodic
  refine ⟨B/qLo,div_nonneg hB hqLo.le,?_⟩
  intro N hN i x
  let l := g.time N i.castSucc
  let r := g.time N i.succ
  have hlr : l < r := g.time_increasing N hN i
  have hosc : ∀ s ∈ Icc l r, ∀ y, |g.a (s,y)*g.q (s,y)-g.a (r,y)*g.q (r,y)| ≤ B*g.tau N := by
    intro s hs y
    have hd (u : ℝ) (_hu : u ∈ Icc l r) :=
      (smooth_slice_derivative_x _ (g.smooth_a.mul g.smooth_q) u y).hasDerivWithinAt (s := Icc l r)
    have hb (u : ℝ) (hu : u ∈ Icc l r) :
        ‖partialX (fun w => g.a w*g.q w) (u,y)‖ ≤ B := by
      exact hder u ⟨(g.time_mem N hN i.castSucc).1.trans hu.1,
        hu.2.trans (g.time_mem N hN i.succ).2⟩ y
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc l r)
      (show r ∈ Icc l r from ⟨hlr.le,le_rfl⟩) hs
    have hdif : |s-r| ≤ r-l := by rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1]
    have hh' : |g.a (s,y)*g.q (s,y)-g.a (r,y)*g.q (r,y)| ≤ B*|s-r| := by
      simpa only [Real.norm_eq_abs] using hh
    calc
      _ ≤ B*|s-r| := hh'
      _ ≤ B*(r-l) := mul_le_mul_of_nonneg_left hdif hB
      _ = B*g.tau N := by rw [g.time_step N i]
  have hh := averagedPrice_error_bound l r (B*g.tau N) hlr g.a g.q
    g.smooth_a.continuous g.smooth_q.continuous (g.positive_q r (g.time_mem N hN i.succ)) hosc x
  change |averagedPrice l r g.a g.q x-g.a (r,x)| ≤ _
  refine hh.trans ?_
  have hqe := (hqb r (g.time_mem N hN i.succ) x).1
  have hden := div_le_div_of_nonneg_left (mul_nonneg hB (g.tau_positive N hN).le) hqLo hqe
  convert hden using 1 <;> ring

/-- Explicit uniform convergence over every step index and every price.
Only the fixed smooth scalar stage is involved. -/
theorem grid_price_consistency_eventually (g : SmoothPeriodicScalarCurve)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (n+1), ∀ x,
      |(g.averagedCoeff (n+1) (Nat.succ_pos n) i).a x-
        g.a (g.time (n+1) i.succ,x)| < ε := by
  obtain ⟨C,hC,hbound⟩ := g.grid_price_uniform_consistency
  have ht : Tendsto (fun n : ℕ => C*g.tau (n+1)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul g.T).const_mul C
    simpa only [tau,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul,mul_zero] using hh
  have he : ∀ᶠ n : ℕ in atTop, C*g.tau (n+1) < ε := ht.eventually (Iio_mem_nhds hε)
  filter_upwards [he] with n hn
  intro i x
  exact (hbound (n+1) (Nat.succ_pos n) i x).trans_lt hn
end SmoothPeriodicScalarCurve
end
end LSV
