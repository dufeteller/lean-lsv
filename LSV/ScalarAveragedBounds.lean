import LSV.ScalarCurveGrid

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- A true compact time average retains scalar lower and upper bounds. -/
theorem compact_time_average_bounds (l r lo hi : ℝ) (hlr : l < r)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hb : ∀ t ∈ Icc l r, lo ≤ F t ∧ F t ≤ hi) :
    lo ≤ (∫ t in Icc l r, F t)/(r-l) ∧
      (∫ t in Icc l r, F t)/(r-l) ≤ hi := by
  have hLo := intervalIntegral.integral_mono_on (μ := volume) hlr.le
    (continuous_const.intervalIntegrable l r) (hF.intervalIntegrable l r)
    (fun t ht => (hb t ht).1)
  have hHi := intervalIntegral.integral_mono_on (μ := volume) hlr.le
    (hF.intervalIntegrable l r) (continuous_const.intervalIntegrable l r)
    (fun t ht => (hb t ht).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hlr.le,
    ← integral_Icc_eq_integral_Ioc] at hLo
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hlr.le,
    ← integral_Icc_eq_integral_Ioc] at hHi
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hlr)).mpr
    simpa only [mul_comm] using hLo
  · apply (div_le_iff₀ (sub_pos.mpr hlr)).mpr
    simpa only [mul_comm] using hHi

/-- Uniform ellipticity of the exact averaged price coefficient from scalar
bounds on a and q. The constants are independent of the length of the step. -/
theorem averagedPrice_bounds (l r aLo aHi qLo qHi : ℝ) (hlr : l < r)
    (haLo : 0 ≤ aLo) (hqLo : 0 < qLo)
    (a q : ℝ × ℝ → ℝ) (ha : Continuous a) (hq : Continuous q)
    (hab : ∀ t ∈ Icc l r, ∀ x, aLo ≤ a (t,x) ∧ a (t,x) ≤ aHi)
    (hqb : ∀ t ∈ Icc l r, ∀ x, qLo ≤ q (t,x) ∧ q (t,x) ≤ qHi) (x : ℝ) :
    aLo*qLo/qHi ≤ averagedPrice l r a q x ∧
      averagedPrice l r a q x ≤ aHi*qHi/qLo := by
  have hend : r ∈ Icc l r := ⟨hlr.le,le_rfl⟩
  have hqe : 0 < q (r,x) := hqLo.trans_le (hqb r hend x).1
  have hqHi : 0 < qHi := hqe.trans_le (hqb r hend x).2
  have haHi : 0 ≤ aHi := haLo.trans ((hab r hend x).1.trans (hab r hend x).2)
  have hF : Continuous (fun t => a (t,x)*q (t,x)) :=
    (ha.mul hq).comp (continuous_id.prodMk continuous_const)
  have hb : ∀ t ∈ Icc l r, aLo*qLo ≤ a (t,x)*q (t,x) ∧ a (t,x)*q (t,x) ≤ aHi*qHi := by
    intro t ht
    obtain ⟨hal,hah⟩ := hab t ht x
    obtain ⟨hql,hqh⟩ := hqb t ht x
    constructor
    · exact mul_le_mul hal hql hqLo.le (haLo.trans hal)
    · exact mul_le_mul hah hqh (hqLo.le.trans hql) haHi
  obtain ⟨havgLo,havgHi⟩ := compact_time_average_bounds l r (aLo*qLo) (aHi*qHi) hlr _ hF hb
  have he : averagedPrice l r a q x =
      ((∫ t in Icc l r, a (t,x)*q (t,x))/(r-l))/q (r,x) := by
    dsimp [averagedPrice,timeSliceIntegral]
    rw [div_div]
  rw [he]
  constructor
  · calc
      aLo*qLo/qHi ≤ aLo*qLo/q (r,x) :=
        div_le_div_of_nonneg_left (mul_nonneg haLo hqLo.le) hqe (hqb r hend x).2
      _ ≤ _ := div_le_div_of_nonneg_right havgLo hqe.le
  · calc
      _ ≤ aHi*qHi/q (r,x) := div_le_div_of_nonneg_right havgHi hqe.le
      _ ≤ aHi*qHi/qLo :=
        div_le_div_of_nonneg_left (mul_nonneg haHi hqHi.le) hqLo (hqb r hend x).1


/-- Compactness and spatial periodicity DERIVE global scalar bounds on the
fixed time cylinder. Positivity outside that cylinder is not required. -/
theorem positive_periodic_cylinder_bounds (T L : ℝ) (hL : 0 < L)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hp : ∀ t ∈ Icc 0 T, ∀ x, 0 < F (t,x))
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) L) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ x, c ≤ F (t,x) ∧ F (t,x) ≤ C := by
  let K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hpos : ∀ w ∈ K, F w ≠ 0 := fun w hw => ne_of_gt (hp w.1 hw.1 w.2)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨I,hI⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.inv₀ hpos)
  have hIpos : 0 < |I|+1 := by positivity
  refine ⟨1/(|I|+1),|B|+1,by positivity,by positivity,?_⟩
  intro t ht x
  let x0 := toIcoMod hL 0 x
  have hx0 : x0 ∈ Icc 0 L := ⟨left_le_toIcoMod hL 0 x,
    by simpa using (toIcoMod_lt_right hL 0 x).le⟩
  have he : F (t,x)=F (t,x0) := ((hper t).sub_zsmul_eq (toIcoDiv hL 0 x)).symm
  rw [he]
  have hFp := hp t ht x0
  have hInv : 1/F (t,x0) ≤ |I|+1 := by
    have hi := hI (t,x0) ⟨ht,hx0⟩
    change ‖(F (t,x0))⁻¹‖ ≤ I at hi
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hFp)] at hi
    simpa only [one_div] using hi.trans (by linarith [le_abs_self I] : I ≤ |I|+1)
  constructor
  · apply (div_le_iff₀ hIpos).mpr
    have hm := (div_le_iff₀ hFp).mp hInv
    nlinarith
  · have hb := hB (t,x0) ⟨ht,hx0⟩
    change ‖F (t,x0)‖ ≤ B at hb
    rw [Real.norm_eq_abs,abs_of_pos hFp] at hb
    exact hb.trans (by linarith [le_abs_self B])

namespace SmoothPeriodicScalarCurve
/-- Any scalar bounds on the fixed time cylinder control ALL constructed
grid coefficients with the same constants. No dependence on N occurs. -/
theorem grid_price_bounds (g : SmoothPeriodicScalarCurve) (aLo aHi qLo qHi : ℝ)
    (haLo : 0 ≤ aLo) (hqLo : 0 < qLo)
    (hab : ∀ t ∈ Icc 0 g.T, ∀ x, aLo ≤ g.a (t,x) ∧ g.a (t,x) ≤ aHi)
    (hqb : ∀ t ∈ Icc 0 g.T, ∀ x, qLo ≤ g.q (t,x) ∧ g.q (t,x) ≤ qHi)
    (N : ℕ) (hN : 0 < N) (i : Fin N) (x : ℝ) :
    aLo*qLo/qHi ≤ (g.averagedCoeff N hN i).a x ∧
      (g.averagedCoeff N hN i).a x ≤ aHi*qHi/qLo := by
  apply averagedPrice_bounds _ _ _ _ _ _ (g.time_increasing N hN i) haLo hqLo
    g.a g.q g.smooth_a.continuous g.smooth_q.continuous
  · intro t ht
    exact hab t ⟨(g.time_mem N hN i.castSucc).1.trans ht.1,
      ht.2.trans (g.time_mem N hN i.succ).2⟩
  · intro t ht
    exact hqb t ⟨(g.time_mem N hN i.castSucc).1.trans ht.1,
      ht.2.trans (g.time_mem N hN i.succ).2⟩

/-- Uniform ellipticity for every grid is obtained solely from the smooth
scalar curve's primitive positivity, continuity and periodicity. -/
theorem grid_price_uniform_ellipticity (g : SmoothPeriodicScalarCurve) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N (hN : 0 < N) (i : Fin N) x,
      c ≤ (g.averagedCoeff N hN i).a x ∧ (g.averagedCoeff N hN i).a x ≤ C := by
  obtain ⟨aLo,aHi,haLo,haHi,hab⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx g.initial.hLx
    g.a g.smooth_a.continuous (fun t _ x => g.positive_a t x) g.periodic_a
  obtain ⟨qLo,qHi,hqLo,hqHi,hqb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx g.initial.hLx
    g.q g.smooth_q.continuous g.positive_q g.periodic_q
  exact ⟨aLo*qLo/qHi,aHi*qHi/qLo,by positivity,by positivity,
    fun N hN i x => g.grid_price_bounds aLo aHi qLo qHi haLo.le hqLo hab hqb N hN i x⟩
end SmoothPeriodicScalarCurve
end
end LSV
