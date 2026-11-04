import LSV.ConcreteDriftApproximation
import Mathlib.Algebra.Order.ToIntervalMod

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Periodization in the factor coordinate only. The support hypothesis
below makes this sum locally finite, including at the joins. -/
def factorPeriodization (L : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑' k : ℤ, f (z.1, z.2+(k:ℝ)*L)

/-- A centred periodic representative never increases the absolute
coordinate. This permits transferring growth bounds from the cell to
the entire periodic lift. -/
theorem periodic_value_centered (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2*R)) (y : ℝ) :
    ∃ c : ℝ, |c| ≤ R ∧ |c| ≤ |y| ∧ f y=f c := by
  have hL : 0 < 2*R := by positivity
  let c := toIcoMod hL (-R) y
  have hc := toIcoMod_mem_Ico hL (-R) y
  have hab : |c| ≤ R := by
    change -R ≤ c ∧ c < -R+2*R at hc
    exact abs_le.mpr ⟨hc.1,by linarith [hc.2]⟩
  refine ⟨c,hab,?_,?_⟩
  · by_cases hy : |y| < R
    · have hcy : c=y := (toIcoMod_eq_self hL).mpr
        ⟨by linarith [neg_le_abs y],by linarith [le_abs_self y]⟩
      rw [hcy]
    · exact hab.trans (le_of_not_gt hy)
  · exact (hf.sub_zsmul_eq (toIcoDiv hL (-R) y)).symm

theorem factorPeriodization_periodic (L : ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ) :
    Function.Periodic (fun y => factorPeriodization L f (t,y)) L := by
  intro y
  change (∑' k : ℤ, f (t,(y+L)+(k:ℝ)*L))=∑' k : ℤ, f (t,y+(k:ℝ)*L)
  calc
    _ = ∑' k : ℤ, f (t,y+((k+1:ℤ):ℝ)*L) := by
      apply tsum_congr
      intro k
      congr 2
      push_cast
      ring
    _ = _ := (Equiv.addRight (1:ℤ)).tsum_eq (fun k : ℤ => f (t,y+(k:ℝ)*L))

theorem factorPeriodization_smooth (L R : ℝ) (hL : 0 < L)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ t y, R ≤ |y| → f (t,y)=0) :
    ContDiff ℝ ∞ (factorPeriodization L f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨N,hN⟩ := exists_nat_gt ((R+|z.2|+1)/L)
  have hNL : R+|z.2|+1 < (N:ℝ)*L := (div_lt_iff₀ hL).mp hN
  let s : Finset ℤ := Finset.Icc (-(N:ℤ)) N
  have hsmooth : ContDiff ℝ ∞ (fun w : ℝ × ℝ => ∑ k ∈ s, f (w.1,w.2+(k:ℝ)*L)) := by
    apply ContDiff.sum
    intro k hk
    exact hf.comp (by fun_prop)
  apply hsmooth.contDiffAt.congr_of_eventuallyEq
  have hnear : ∀ᶠ w : ℝ × ℝ in 𝓝 z, |w.2-z.2| < 1 := by
    have hc : Continuous (fun w : ℝ × ℝ => |w.2-z.2|) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp : |z.2-z.2| < (1:ℝ)))
  filter_upwards [hnear] with w hw
  apply tsum_eq_sum
  intro k hk
  apply hzero
  have hw' : |w.2| < |z.2|+1 := by
    have hh := abs_add_le (w.2-z.2) z.2
    rw [sub_add_cancel] at hh
    linarith
  have hk' : k < -(N:ℤ) ∨ (N:ℤ) < k := by
    simpa only [s,Finset.mem_Icc,not_and_or,not_le] using hk
  rcases hk' with hk' | hk'
  · have hkR : (k:ℝ) < -(N:ℝ) := by exact_mod_cast hk'
    have hm := mul_lt_mul_of_pos_right hkR hL
    have hwle := le_abs_self w.2
    have hnabs := neg_le_abs (w.2+(k:ℝ)*L)
    nlinarith
  · have hkR : (N:ℝ) < (k:ℝ) := by exact_mod_cast hk'
    have hm := mul_lt_mul_of_pos_right hkR hL
    have hwle := neg_le_abs w.2
    have hnabs := le_abs_self (w.2+(k:ℝ)*L)
    nlinarith

theorem factorPeriodization_eq_of_margin (L R : ℝ) (hL : 0 < L)
    (f : ℝ × ℝ → ℝ)
    (hzero : ∀ t y, R ≤ |y| → f (t,y)=0)
    (t y : ℝ) (hy : |y|+R < L) : factorPeriodization L f (t,y)=f (t,y) := by
  have hz : ∀ k : ℤ, k≠0 → f (t,y+(k:ℝ)*L)=0 := by
    intro k hk
    apply hzero
    have hcases : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hcases with hk' | hk'
    · have hkR : (k:ℝ) ≤ -1 := by exact_mod_cast hk'
      have hm := mul_le_mul_of_nonneg_right hkR hL.le
      have hh := le_abs_self y
      have hh' := neg_le_abs (y+(k:ℝ)*L)
      nlinarith
    · have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk'
      have hm := mul_le_mul_of_nonneg_right hkR hL.le
      have hh := neg_le_abs y
      have hh' := le_abs_self (y+(k:ℝ)*L)
      nlinarith
  simpa only [factorPeriodization,Int.cast_zero,zero_mul,add_zero] using
    (tsum_eq_single (0:ℤ) hz)

/-- On the closed centred cell, all nonzero translates vanish. The strict
support margin also yields agreement on a neighbourhood of its endpoints. -/
theorem factorPeriodization_eq_on_centered (L R : ℝ) (hL : 0 < L)
    (hR : R < L/2) (f : ℝ × ℝ → ℝ)
    (hzero : ∀ t y, R ≤ |y| → f (t,y)=0)
    (t y : ℝ) (hy : |y| ≤ L/2) : factorPeriodization L f (t,y)=f (t,y) :=
  factorPeriodization_eq_of_margin L R hL f hzero t y (by linarith)

theorem factorPeriodization_eventuallyEq (L R : ℝ) (hL : 0 < L)
    (f : ℝ × ℝ → ℝ) (hzero : ∀ t y, R ≤ |y| → f (t,y)=0)
    (z : ℝ × ℝ) (hz : |z.2|+R < L) : factorPeriodization L f =ᶠ[𝓝 z] f := by
  have hc : Continuous (fun w : ℝ × ℝ => |w.2|+R) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  exact factorPeriodization_eq_of_margin L R hL f hzero w.1 w.2 hw

def driftTorusRadius (n : ℕ) : ℝ := 2*((n:ℝ)+1)+2

def periodicFactorDrift (n : ℕ) (b : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  factorPeriodization (2*driftTorusRadius n) (smoothedFactorDrift n b)

theorem driftTorusRadius_pos (n : ℕ) : 0 < driftTorusRadius n := by
  unfold driftTorusRadius
  positivity

theorem periodicFactorDrift_smooth (n : ℕ) (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    ContDiff ℝ ∞ (periodicFactorDrift n b) := by
  apply factorPeriodization_smooth (2*driftTorusRadius n) (2*((n:ℝ)+1)+1)
    (by have := driftTorusRadius_pos n; positivity)
    _ (smoothedFactorDrift_smooth n b hb hgrowth)
  exact smoothedFactorDrift_zero_outside n b

theorem periodicFactorDrift_periodic (n : ℕ) (b : ℝ × ℝ → ℝ) (t : ℝ) :
    Function.Periodic (fun y => periodicFactorDrift n b (t,y)) (2*driftTorusRadius n) :=
  factorPeriodization_periodic _ _ t

theorem periodicFactorDrift_eq_smoothed (n : ℕ) (b : ℝ × ℝ → ℝ)
    (t y : ℝ) (hy : |y| ≤ driftTorusRadius n) :
    periodicFactorDrift n b (t,y)=smoothedFactorDrift n b (t,y) := by
  apply factorPeriodization_eq_on_centered (2*driftTorusRadius n) (2*((n:ℝ)+1)+1)
    (by have := driftTorusRadius_pos n; positivity)
    (by unfold driftTorusRadius; linarith) _ (smoothedFactorDrift_zero_outside n b)
  linarith

theorem periodicFactorDrift_uniform_growth (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      |periodicFactorDrift n b (t,y)| ≤ C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := smoothedFactorDrift_uniform_growth b hb hgrowth e he
  refine ⟨C,hC,?_⟩
  intro n t y hy
  rw [periodicFactorDrift_eq_smoothed n b t y hy]
  exact hbound n t y

theorem periodicFactorDrift_uniform_one_sided (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b)
    (Cd : ℝ) (hCd : 0 ≤ Cd) (hdrift : ∀ t y, y*b (t,y) ≤ Cd*(1+y^2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      y*periodicFactorDrift n b (t,y) ≤ D*(1+y^2) := by
  obtain ⟨D,hD,hbound⟩ := smoothedFactorDrift_uniform_one_sided b hb hgrowth Cd hCd hdrift
  refine ⟨D,hD,?_⟩
  intro n t y hy
  rw [periodicFactorDrift_eq_smoothed n b t y hy]
  exact hbound n t y

theorem periodicFactorDrift_uniform_global_growth (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y,
      |periodicFactorDrift n b (t,y)| ≤ C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := periodicFactorDrift_uniform_growth b hb hgrowth e he
  refine ⟨C,hC,?_⟩
  intro n t y
  obtain ⟨c,hc,hcy,heq⟩ := periodic_value_centered _ (driftTorusRadius_pos n)
    (fun y => periodicFactorDrift n b (t,y)) (periodicFactorDrift_periodic n b t) y
  rw [heq]
  apply (hbound n t c hc).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hs : c^2 ≤ y^2 := by nlinarith [sq_abs c,sq_abs y,abs_nonneg c,abs_nonneg y]
  exact mul_le_mul_of_nonneg_left hs he.le

theorem periodicFactorDrift_ae_tendsto (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hgrowth : FactorSubGaussianGrowth b) :
    ∀ᵐ z ∂volume, Tendsto (fun n => periodicFactorDrift n b z) atTop (𝓝 (b z)) := by
  filter_upwards [smoothedFactorDrift_ae_tendsto b hb hgrowth] with z hz
  apply hz.congr'
  have hn : ∀ᶠ n : ℕ in atTop, |z.2| ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z.2|)
  filter_upwards [hn] with n hn
  exact (periodicFactorDrift_eq_smoothed n b z.1 z.2 (by
    unfold driftTorusRadius
    have := Nat.cast_nonneg (α:=ℝ) n
    linarith)).symm

/-- The actual approximation for a drift given only on the original time
interval. Its hypotheses below are exactly the Borel/growth/one-sided
part of (H3); there is no regularity hypothesis on the drift. -/
def originalDriftApproximation (T : ℝ) (n : ℕ) (b : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  periodicFactorDrift n (extendedFactorDrift T b)

theorem originalDriftApproximation_properties (T : ℝ) (b : ℝ × ℝ → ℝ)
    (hb : Measurable b)
    (hgrowth : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ y, |b (t,y)| ≤ C*Real.exp (e*y^2))
    (Cd : ℝ) (hCd : 0 ≤ Cd)
    (hdrift : ∀ t ∈ Icc 0 T, ∀ y, y*b (t,y) ≤ Cd*(1+y^2)) :
    (∀ n, ContDiff ℝ ∞ (originalDriftApproximation T n b)) ∧
    (∀ n t, Function.Periodic (fun y => originalDriftApproximation T n b (t,y))
      (2*driftTorusRadius n)) ∧
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      |originalDriftApproximation T n b (t,y)| ≤ C*Real.exp (e*y^2)) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      y*originalDriftApproximation T n b (t,y) ≤ D*(1+y^2)) ∧
    (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T},
      Tendsto (fun n => originalDriftApproximation T n b z) atTop (𝓝 (b z))) := by
  let b₀ := extendedFactorDrift T b
  have hm := extendedFactorDrift_measurable T b hb
  have hg := extendedFactorDrift_growth T b hgrowth
  refine ⟨fun n => periodicFactorDrift_smooth n b₀ hm hg,
    fun n t => periodicFactorDrift_periodic n b₀ t,
    periodicFactorDrift_uniform_growth b₀ hm hg,
    periodicFactorDrift_uniform_one_sided b₀ hm hg Cd hCd
      (extendedFactorDrift_one_sided T b Cd hCd hdrift),?_⟩
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Icc 0 T} :=
    measurableSet_Icc.preimage measurable_fst
  filter_upwards [(periodicFactorDrift_ae_tendsto b₀ hm hg).filter_mono ae_restrict_le,
    ae_restrict_mem hset] with z hz ht
  simpa only [originalDriftApproximation,b₀,extendedFactorDrift,ite_eq_left ht] using hz

end
end LSV
