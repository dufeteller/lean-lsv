import LSV.LpFunctionalBoundedRepresentation
import LSV.WeightedProducts
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Signed dual power; separating the sign avoids an unnecessary moment of D. -/
def signedDualPower (r x : ℝ) : ℝ := if 0≤x then |x|^(r-1) else -|x|^(r-1)

theorem signedDualPower_abs (r x : ℝ) : |signedDualPower r x|=|x|^(r-1) := by
  unfold signedDualPower
  split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (r-1))]

theorem signedDualPower_mul (r x : ℝ) (hr : 1<r) : x*signedDualPower r x=|x|^r := by
  have hp : |x| *|x|^(r-1)=|x|^r := by
    rw [←Real.rpow_one_add' (abs_nonneg x) (by linarith : 1+(r-1)≠0)]
    congr 1 <;> ring
  unfold signedDualPower
  by_cases hx : 0≤x
  · rw [if_pos hx,←hp,abs_of_nonneg hx]
  · rw [if_neg hx,←hp,abs_of_neg (lt_of_not_ge hx)]
    ring

theorem signedDualPower_measurable (r : ℝ) : Measurable (signedDualPower r) := by
  unfold signedDualPower
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_id.norm.pow_const (r-1)) (measurable_id.norm.pow_const (r-1)).neg

private theorem conjugate_power_bound (r s X B : ℝ) (hrs : r.HolderConjugate s)
    (hX : 0≤X) (hB : 0≤B) (h : X≤B*X^(1/s)) : X≤B^r := by
  by_cases hz : X=0
  · rw [hz]; exact Real.rpow_nonneg hB r
  have hXp : 0<X := lt_of_le_of_ne hX (Ne.symm hz)
  have he : X^(1/r)*X^(1/s)=X := by
    rw [←Real.rpow_add hXp]
    have hh := hrs.one_div_add_one_div
    norm_num at hh
    simp only [one_div]
    rw [hh,Real.rpow_one]
  have hsmall : X^(1/r)≤B := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hXp (1/s))).mp
    simpa only [mul_comm] using he.le.trans h
  have hp:=Real.rpow_le_rpow (Real.rpow_nonneg hX (1/r)) hsmall hrs.nonneg
  rw [←Real.rpow_mul hX,one_div_mul_cancel hrs.ne_zero,Real.rpow_one] at hp
  exact hp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- The exact conjugate-exponent moment of a functional's density is a
conclusion. Only its already proved representation on bounded tests is used;
the sign-power tests are truncated before applying the functional. -/
theorem lpFunctional_density_power_bound (r s : ℝ) (hrs : r.HolderConjugate s)
    [Fact (1≤ENNReal.ofReal s)]
    (Λ : Lp ℝ (ENNReal.ofReal s) μ →L[ℝ] ℝ)
    (D : Ω→ℝ) (hDm : Measurable D) (hD : Integrable D μ)
    (hset : ∀ (A : Set Ω) (hA : MeasurableSet A), (∫ z in A,D z ∂μ)=
      Λ (indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μ A) (1:ℝ))) :
    Integrable (fun z=>|D z|^r) μ ∧ (∫ z,|D z|^r ∂μ)≤‖Λ‖^r := by
  let A := fun n : ℕ=>{z | |D z|≤(n:ℝ)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hDm.norm measurable_const
  let f := fun n : ℕ=>(A n).indicator (fun z=>signedDualPower r (D z))
  let F := fun n : ℕ=>(A n).indicator (fun z=>|D z|^r)
  have hfm (n : ℕ) : Measurable (f n) := ((signedDualPower_measurable r).comp hDm).indicator (hA n)
  have hFm (n : ℕ) : Measurable (F n) := (hDm.norm.pow_const r).indicator (hA n)
  have hfbound (n : ℕ) (z : Ω) : |f n z|≤(n:ℝ)^(r-1) := by
    by_cases hz:z∈A n
    · dsimp only [f]; rw [indicator_of_mem hz,signedDualPower_abs]
      exact Real.rpow_le_rpow (abs_nonneg _) hz hrs.sub_one_pos.le
    · simp only [f,indicator_of_notMem hz,abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hfmem (n : ℕ) : MemLp (f n) (ENNReal.ofReal s) μ :=
    MemLp.of_bound (hfm n).aestronglyMeasurable _ (ae_of_all _ (fun z=>by
      simpa only [Real.norm_eq_abs] using hfbound n z))
  have hFnonneg (n : ℕ) (z : Ω) : 0≤F n z := by
    exact indicator_nonneg (fun z _=>Real.rpow_nonneg (abs_nonneg (D z)) r) z
  have hFi (n : ℕ) : Integrable (F n) μ := by
    apply (integrable_const ((n:ℝ)^r)).mono' (hFm n).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hFnonneg n z)]
    by_cases hz:z∈A n
    · rw [show F n z=|D z|^r by exact indicator_of_mem hz _]
      exact Real.rpow_le_rpow (abs_nonneg _) hz hrs.nonneg
    · rw [show F n z=0 by exact indicator_of_notMem hz _]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) r
  have hpow (n : ℕ) (z : Ω) : |f n z|^s=F n z := by
    by_cases hz:z∈A n
    · dsimp only [f,F]
      rw [indicator_of_mem hz,indicator_of_mem hz,signedDualPower_abs,
        ←Real.rpow_mul (abs_nonneg (D z)),hrs.sub_one_mul_conj]
    · simp only [f,F,indicator_of_notMem hz,abs_zero,Real.zero_rpow hrs.symm.ne_zero]
  have hprod (n : ℕ) (z : Ω) : D z*f n z=F n z := by
    by_cases hz:z∈A n
    · dsimp only [f,F]
      rw [indicator_of_mem hz,indicator_of_mem hz,signedDualPower_mul r (D z) hrs.lt]
    · simp only [f,F,indicator_of_notMem hz,mul_zero]
  have hFnorm (n : ℕ) : ‖(hfmem n).toLp (f n)‖=(∫ z,F n z ∂μ)^(1/s) := by
    rw [Lp.norm_toLp,MemLp.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hrs.symm.pos).ne' ENNReal.ofReal_ne_top (hfmem n),
      ENNReal.toReal_ofReal hrs.symm.nonneg]
    simp only [Real.norm_eq_abs,hpow]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (hFnonneg n)) _)]
    simp only [one_div]
  have hbound (n : ℕ) : (∫ z,F n z ∂μ)≤‖Λ‖^r := by
    have he:=lpFunctional_bounded_representation μ (ENNReal.ofReal s) ENNReal.ofReal_ne_top
      Λ D hD hset (f n) (hfm n) ((n:ℝ)^(r-1))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hfbound n) (hfmem n)
    simp only [hprod] at he
    apply conjugate_power_bound r s _ _ hrs (integral_nonneg (hFnonneg n)) (norm_nonneg Λ)
    rw [←hFnorm n]
    rw [←he]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using Λ.le_opNorm ((hfmem n).toLp (f n)))
  apply nonnegative_fatou_bound F (fun z=>|D z|^r) (‖Λ‖^r) hFi
    (hDm.norm.pow_const r).aestronglyMeasurable
    (fun n=>ae_of_all _ (hFnonneg n)) (ae_of_all _ (fun z=>Real.rpow_nonneg (abs_nonneg _) _)) hbound
  exact ae_of_all _ (fun z=>by
    have hlarge : ∀ᶠ n : ℕ in atTop, |D z|≤(n:ℝ) :=
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |D z|))
    apply tendsto_const_nhds.congr'
    filter_upwards [hlarge] with n hn
    change |D z|^r = (A n).indicator (fun z=>|D z|^r) z
    exact (indicator_of_mem (show z∈A n from hn) (fun z=>|D z|^r)).symm)

end
end LSV
