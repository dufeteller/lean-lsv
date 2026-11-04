import LSV.FactorPeriodization

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Periodization along a single coordinate direction. Smoothness below
is proved by a locally finite sum, including at the joins. -/
def coordinatePeriodization (L : ℝ) (e : E) (f : E → ℝ) (z : E) : ℝ :=
  ∑' k : ℤ, f (z+((k:ℝ)*L) • e)

theorem coordinatePeriodization_translate (L : ℝ) (e : E) (f : E → ℝ) (z : E) :
    coordinatePeriodization L e f (z+L • e)=coordinatePeriodization L e f z := by
  change (∑' k : ℤ, f ((z+L • e)+((k:ℝ)*L) • e))=∑' k : ℤ, f (z+((k:ℝ)*L) • e)
  calc
    _ = ∑' k : ℤ, f (z+(((k+1:ℤ):ℝ)*L) • e) := by
      apply tsum_congr
      intro k
      congr 1
      push_cast
      rw [add_mul,one_mul,add_smul]
      abel
    _ = _ := (Equiv.addRight (1:ℤ)).tsum_eq (fun k : ℤ => f (z+((k:ℝ)*L) • e))

theorem coordinatePeriodization_smooth (L R : ℝ) (hL : 0 < L)
    (p : E →L[ℝ] ℝ) (e : E) (he : p e=1)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hz : ∀ z, R ≤ |p z| → f z=0) :
    ContDiff ℝ ∞ (coordinatePeriodization L e f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨N,hN⟩ := exists_nat_gt ((R+|p z|+1)/L)
  have hNL := (div_lt_iff₀ hL).mp hN
  let s : Finset ℤ := Finset.Icc (-(N:ℤ)) N
  have hs : ContDiff ℝ ∞ (fun w : E => ∑ k ∈ s, f (w+((k:ℝ)*L) • e)) := by
    apply ContDiff.sum
    intro k hk
    exact hf.comp (contDiff_id.add contDiff_const)
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hnear : ∀ᶠ w in 𝓝 z, |p w-p z| < 1 :=
    (p.continuous.sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by simp : |p z-p z| < (1:ℝ)))
  filter_upwards [hnear] with w hw
  apply tsum_eq_sum
  intro k hk
  apply hz
  have hw' : |p w| < |p z|+1 := by
    have hh := abs_add_le (p w-p z) (p z)
    rw [sub_add_cancel] at hh
    linarith
  have hp : p (w+((k:ℝ)*L) • e)=p w+(k:ℝ)*L := by simp [he]
  rw [hp]
  have hk' : k < -(N:ℤ) ∨ (N:ℤ) < k := by
    simpa only [s,Finset.mem_Icc,not_and_or,not_le] using hk
  rcases hk' with hk' | hk'
  · have hkR : (k:ℝ) < -(N:ℝ) := by exact_mod_cast hk'
    have hm := mul_lt_mul_of_pos_right hkR hL
    nlinarith [le_abs_self (p w),neg_le_abs (p w+(k:ℝ)*L)]
  · have hkR : (N:ℝ) < (k:ℝ) := by exact_mod_cast hk'
    have hm := mul_lt_mul_of_pos_right hkR hL
    nlinarith [neg_le_abs (p w),le_abs_self (p w+(k:ℝ)*L)]

theorem coordinatePeriodization_eq_of_margin (L R : ℝ) (hL : 0 < L)
    (p : E →L[ℝ] ℝ) (e : E) (he : p e=1) (f : E → ℝ)
    (hz : ∀ z, R ≤ |p z| → f z=0) (z : E) (hmargin : |p z|+R < L) :
    coordinatePeriodization L e f z=f z := by
  have hzero : ∀ k : ℤ, k ≠ 0 → f (z+((k:ℝ)*L) • e)=0 := by
    intro k hk
    apply hz
    have hp : p (z+((k:ℝ)*L) • e)=p z+(k:ℝ)*L := by simp [he]
    rw [hp]
    have hk' : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hk' with hk' | hk'
    · have hkR : (k:ℝ) ≤ -1 := by exact_mod_cast hk'
      have hm := mul_le_mul_of_nonneg_right hkR hL.le
      nlinarith [le_abs_self (p z),neg_le_abs (p z+(k:ℝ)*L)]
    · have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk'
      have hm := mul_le_mul_of_nonneg_right hkR hL.le
      nlinarith [neg_le_abs (p z),le_abs_self (p z+(k:ℝ)*L)]
  simpa only [coordinatePeriodization,Int.cast_zero,zero_mul,zero_smul,add_zero] using
    tsum_eq_single (0:ℤ) hzero

theorem coordinatePeriodization_eventuallyEq (L R : ℝ) (hL : 0 < L)
    (p : E →L[ℝ] ℝ) (e : E) (he : p e=1) (f : E → ℝ)
    (hz : ∀ z, R ≤ |p z| → f z=0) (z : E) (hmargin : |p z|+R < L) :
    coordinatePeriodization L e f =ᶠ[𝓝 z] f := by
  have hc : Continuous (fun w : E => |p w|+R) := p.continuous.abs.add continuous_const
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hmargin)] with w hw
  exact coordinatePeriodization_eq_of_margin L R hL p e he f hz w hw

/-- Periodizing one coordinate preserves periodicity in another. -/
theorem coordinatePeriodization_preserves_translate (L : ℝ) (e w : E) (f : E → ℝ)
    (hf : ∀ z, f (z+w)=f z) (z : E) :
    coordinatePeriodization L e f (z+w)=coordinatePeriodization L e f z := by
  apply tsum_congr
  intro k
  rw [show (z+w)+((k:ℝ)*L) • e=(z+((k:ℝ)*L) • e)+w by abel,hf]

theorem coordinatePeriodization_preserves_zero (L R : ℝ)
    (p : E →L[ℝ] ℝ) (e : E) (he : p e=0) (f : E → ℝ)
    (hf : ∀ z, R ≤ |p z| → f z=0) (z : E) (hz : R ≤ |p z|) :
    coordinatePeriodization L e f z=0 := by
  have hh : ∀ k : ℤ, f (z+((k:ℝ)*L) • e)=0 := by
    intro k
    apply hf
    simpa only [map_add,map_smul,he,smul_zero,add_zero] using hz
  simp only [coordinatePeriodization,hh,tsum_zero]

end
end LSV
