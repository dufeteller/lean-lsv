import LSV.RootWeakLimit
import LSV.WeightedHolderBudgets
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Taking the r-th root contracts the r-th power of the distance to the
original distance. In particular this includes zero densities. -/
theorem density_root_distance_power_le (a b r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    |a^(1/r)-b^(1/r)|^r ≤ |a-b| := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hp (z : ℝ) (hz : 0 ≤ z) : (z^(1/r))^r=z := by
    rw [← Real.rpow_mul hz,one_div_mul_cancel hr0.ne',Real.rpow_one]
  have hordered (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) :
      |x^(1/r)-y^(1/r)|^r ≤ |x-y| := by
    have hxy := Real.rpow_le_rpow hy hyx (one_div_pos.mpr hr0).le
    have h := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hxy)
      (Real.rpow_nonneg hy (1/r)) hr
    rw [sub_add_cancel,hp x hx,hp y hy] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith
  rcases le_total b a with h|h
  · exact hordered a b ha hb h
  · simpa only [abs_sub_comm] using hordered b a hb ha h

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The root is globally Lr whenever the nonnegative density is L1; the
reference measure need not have finite total mass. -/
theorem density_root_memLp (p : Ω → ℝ) (r : ℝ) (hr : 0 < r)
    (hp : Integrable p μ) (hp0 : ∀ᵐ x ∂μ,0 ≤ p x) :
    MemLp (fun x => (p x)^(1/r)) (ENNReal.ofReal r) μ := by
  apply nonnegative_memLp_of_power _ r hr
    (hp.aemeasurable.pow_const (1/r)).aestronglyMeasurable
    (hp0.mono (fun x hx => Real.rpow_nonneg hx _))
  apply hp.congr
  filter_upwards [hp0] with x hx
  rw [← Real.rpow_mul hx,one_div_mul_cancel hr.ne',Real.rpow_one]

/-- Strong L1 convergence of nonnegative densities gives strong Lr
convergence of their r-th roots, for the same sequence and the same limit.
No subsequence or candidate gradient is introduced. -/
theorem density_root_strong_convergence
    (p : ℕ → Ω → ℝ) (q : Ω → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hp : ∀ n,Integrable (p n) μ) (hq : Integrable q μ)
    (hp0 : ∀ n,∀ᵐ x ∂μ,0 ≤ p n x) (hq0 : ∀ᵐ x ∂μ,0 ≤ q x)
    (hlim : Tendsto (fun n => ∫ x,|p n x-q x| ∂μ) atTop (𝓝 0)) :
    (∀ n,Integrable (fun x => |(p n x)^(1/r)-(q x)^(1/r)|^r) μ) ∧
    Tendsto (fun n => ∫ x,|(p n x)^(1/r)-(q x)^(1/r)|^r ∂μ)
      atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => |(p n x)^(1/r)-(q x)^(1/r)|^r) μ :=
    (((hp n).aemeasurable.pow_const (1/r)).sub
      (hq.aemeasurable.pow_const (1/r))).norm.pow_const r |>.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂μ,
      |(p n x)^(1/r)-(q x)^(1/r)|^r ≤ |p n x-q x| := by
    filter_upwards [hp0 n,hq0] with x hx hy
    exact density_root_distance_power_le _ _ r hx hy hr
  have hi (n : ℕ) : Integrable
      (fun x => |(p n x)^(1/r)-(q x)^(1/r)|^r) μ := by
    apply ((hp n).sub hq).abs.mono' (hmeas n)
    filter_upwards [hb n] with x hx
    simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)] using hx
  refine ⟨hi,?_⟩
  apply squeeze_zero (fun n => integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) r))
    (fun n => integral_mono_ae (hi n) ((hp n).sub hq).abs (hb n)) hlim

/-- One already selected density limit has all root convergences at once.
There is no extraction depending on r and no restriction to rational r. -/
theorem same_density_all_root_limits
    (p : ℕ → Ω → ℝ) (q : Ω → ℝ)
    (hp : ∀ n,Integrable (p n) μ) (hq : Integrable q μ)
    (hp0 : ∀ n,∀ᵐ x ∂μ,0 ≤ p n x) (hq0 : ∀ᵐ x ∂μ,0 ≤ q x)
    (hlim : Tendsto (fun n => ∫ x,|p n x-q x| ∂μ) atTop (𝓝 0)) :
    ∀ r : ℝ,1 ≤ r →
      MemLp (fun x => (q x)^(1/r)) (ENNReal.ofReal r) μ ∧
      (∀ n,MemLp (fun x => (p n x)^(1/r)) (ENNReal.ofReal r) μ) ∧
      Tendsto (fun n => ∫ x,|(p n x)^(1/r)-(q x)^(1/r)|^r ∂μ)
        atTop (𝓝 0) := by
  intro r hr
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  exact ⟨density_root_memLp μ q r hr0 hq hq0,
    fun n => density_root_memLp μ (p n) r hr0 (hp n) (hp0 n),
    (density_root_strong_convergence μ p q r hr hp hq hp0 hq0 hlim).2⟩

end
end LSV
