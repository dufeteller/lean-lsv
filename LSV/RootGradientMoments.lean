import LSV.RootRegularization
import Mathlib.Analysis.MeanInequalities

open MeasureTheory Set
namespace LSV
noncomputable section

/-- The root-gradient formula has exactly the density weight p, including
on its zero set. This is algebra of a candidate derivative, not a weak chain
rule in disguise. The derivative identity D=pσ is explicit. -/
theorem rootGradient_score (α p σ D : ℝ) (hα : 0 < α) (hp : 0 ≤ p)
    (hD : D = p*σ) : rootGradient α p D = α*p^α*σ := by
  rw [hD]
  by_cases hz : p = 0
  · simp [rootGradient, hz, Real.zero_rpow (ne_of_gt hα)]
  · have he : p^(α-1)*p = p^α := by
      have hh := Real.rpow_add_one hz (α-1)
      simpa only [sub_add_cancel] using hh.symm
    dsimp [rootGradient]
    calc
      α*p^(α-1)*(p*σ) = α*(p^(α-1)*p)*σ := by ring
      _ = α*p^α*σ := by rw [he]

theorem rootGradient_power_identity (r p σ D : ℝ) (hr : 1 < r) (hp : 0 ≤ p)
    (hD : D = p*σ) :
    |rootGradient (1/r) p D|^r = (1/r)^r*p*|σ|^r := by
  have hr0 : 0 < r := by linarith
  rw [rootGradient_score (1/r) p σ D (one_div_pos.mpr hr0) hp hD]
  simp only [abs_mul, abs_of_nonneg (le_of_lt (one_div_pos.mpr hr0)),
    abs_of_nonneg (Real.rpow_nonneg hp (1/r))]
  rw [Real.mul_rpow (mul_nonneg (le_of_lt (one_div_pos.mpr hr0)) (Real.rpow_nonneg hp (1/r))) (abs_nonneg σ),
    Real.mul_rpow (le_of_lt (one_div_pos.mpr hr0)) (Real.rpow_nonneg hp (1/r)),
    ← Real.rpow_mul hp]
  have he : (1/r)*r = 1 := div_mul_cancel₀ 1 (ne_of_gt hr0)
  rw [he, Real.rpow_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Finiteness of the density-weighted score moment gives exactly the required
rth-power gradient integrability; no square moment of the inverse weight is
substituted for the book's exponent β. -/
theorem integrable_rootGradient_power (p σ D : Ω → ℝ) (r : ℝ) (hr : 1 < r)
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hD : ∀ᵐ x ∂μ, D x = p x*σ x)
    (hi : Integrable (fun x => p x*|σ x|^r) μ) :
    Integrable (fun x => |rootGradient (1/r) (p x) (D x)|^r) μ := by
  apply (hi.const_mul ((1/r)^r)).congr
  filter_upwards [hp,hD] with x hx hd
  rw [rootGradient_power_identity r (p x) (σ x) (D x) hr hx hd]
  ring

/-- Weighted geometric means are integrable from their two first moments.
This supplies a finiteness argument without changing either exponent. -/
theorem integrable_weighted_geometric_mean (E M : Ω → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hE : Integrable E μ) (hM : Integrable M μ)
    (hE0 : ∀ᵐ x ∂μ, 0 ≤ E x) (hM0 : ∀ᵐ x ∂μ, 0 ≤ M x) :
    Integrable (fun x => (E x)^θ*(M x)^(1-θ)) μ := by
  apply ((hE.const_mul θ).add (hM.const_mul (1-θ))).mono'
    ((hE.aemeasurable.pow_const θ).aestronglyMeasurable.mul
      (hM.aemeasurable.pow_const (1-θ)).aestronglyMeasurable)
  filter_upwards [hE0,hM0] with x hx hy
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx θ) (Real.rpow_nonneg hy (1-θ)))]
  exact Real.geom_mean_le_arith_mean2_weighted hθ (sub_nonneg.mpr hθ1) hx hy (by ring)
/-- A weak derivative vanishing on the density's zero set defines an actual
score, without an assumption that p is strictly positive. -/
theorem weak_score_identity (p D : ℝ) (hzero : p = 0 → D = 0) :
    D = p*(D/p) := by
  by_cases hp : p = 0
  · simp [hp, hzero hp]
  · field_simp

/-- Exact exponent factorization used in the book. It is valid at p=0 and
σ=0, and uses precisely β=r/(2-r), not a larger inverse-weight exponent. -/
theorem weighted_score_factorization (p w σ r : ℝ)
    (hp : 0 ≤ p) (hw : 0 < w) (hr : 0 < r) (hr2 : r < 2) :
    p*|σ|^r = (p*w*σ^2)^(r/2)*(p*w^(-(r/(2-r))))^(1-r/2) := by
  by_cases hp0 : p = 0
  · simp [hp0, Real.zero_rpow (by linarith : r/2 ≠ 0)]
  by_cases hs0 : σ = 0
  · simp [hs0, Real.zero_rpow (ne_of_gt hr), Real.zero_rpow (by linarith : r/2 ≠ 0)]
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hss : 0 < |σ| := abs_pos.mpr hs0
  have he : 0 < p*w*σ^2 := mul_pos (mul_pos hpp hw) (sq_pos_of_ne_zero hs0)
  have hm : 0 < p*w^(-(r/(2-r))) := mul_pos hpp (Real.rpow_pos_of_pos hw _)
  rw [Real.rpow_def_of_pos he, Real.rpow_def_of_pos hm, ← Real.exp_add]
  have hlE : Real.log (p*w*σ^2) = Real.log p+Real.log w+2*Real.log |σ| := by
    rw [Real.log_mul (ne_of_gt (mul_pos hpp hw)) (ne_of_gt (sq_pos_of_ne_zero hs0)),
      Real.log_mul (ne_of_gt hpp) (ne_of_gt hw)]
    have hh : Real.log (σ^2) = 2*Real.log |σ| := by
      rw [← sq_abs σ, Real.log_pow]
      norm_num
    rw [hh]
  have hlM : Real.log (p*w^(-(r/(2-r)))) = Real.log p+(-(r/(2-r)))*Real.log w := by
    rw [Real.log_mul (ne_of_gt hpp) (ne_of_gt (Real.rpow_pos_of_pos hw _)), Real.log_rpow hw]
  rw [hlE,hlM]
  have ha : (Real.log p+Real.log w+2*Real.log |σ|)*(r/2)+
      (Real.log p+(-(r/(2-r)))*Real.log w)*(1-r/2) = Real.log p+Real.log |σ| * r := by
    field_simp [ne_of_gt (sub_pos.mpr hr2)]
    <;> ring
  rw [ha, Real.exp_add, Real.exp_log hpp, ← Real.rpow_def_of_pos hss]

/-- Finite weighted score moment from dissipation and the exact inverse-weight
moment, on arbitrary measure spaces. This retains the Heston exponent range. -/
theorem integrable_weighted_score_power (p w σ : Ω → ℝ) (r : ℝ)
    (hr : 0 < r) (hr2 : r < 2) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hE : Integrable (fun x => p x*w x*(σ x)^2) μ)
    (hM : Integrable (fun x => p x*(w x)^(-(r/(2-r)))) μ) :
    Integrable (fun x => p x*|σ x|^r) μ := by
  have hE0 : ∀ᵐ x ∂μ, 0 ≤ p x*w x*(σ x)^2 := by
    filter_upwards [hp,hw] with x hx hy
    exact mul_nonneg (mul_nonneg hx hy.le) (sq_nonneg _)
  have hM0 : ∀ᵐ x ∂μ, 0 ≤ p x*(w x)^(-(r/(2-r))) := by
    filter_upwards [hp,hw] with x hx hy
    exact mul_nonneg hx (Real.rpow_nonneg hy.le _)
  have hi := integrable_weighted_geometric_mean _ _ (r/2) (by linarith) (by linarith) hE hM hE0 hM0
  apply hi.congr
  filter_upwards [hp,hw] with x hx hy
  exact (weighted_score_factorization (p x) (w x) (σ x) r hx hy hr hr2).symm

/-- Exact conversion of the book's inverse-moment budget to its open
regularity interval; in particular g=1 recovers 2ν/(ν+1) for Heston. -/
theorem root_exponent_budget (ν g r : ℝ) (hν : 0 < ν) (hg : 0 ≤ g)
    (hr : 1 < r) (hbudget : r < 2*ν/(ν+g)) :
    r < 2 ∧ (r/(2-r))*g < ν := by
  have hden : 0 < ν+g := by linarith
  have hh := (lt_div_iff₀ hden).mp hbudget
  have hr0 : 0 < r := by linarith
  have hrg : 0 ≤ r*g := mul_nonneg hr0.le hg
  have hr2 : r < 2 := by nlinarith
  refine ⟨hr2, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by linarith : 0 < 2-r)).mpr
  nlinarith

/-- The regularization parameters required by the limit step follow from
1<r<2; they are not independent hypotheses on the density or the model. -/
theorem root_exponent_parameters (r : ℝ) (hr : 1 < r) (hr2 : r < 2) :
    0 < 1/r ∧ 1/r < 1 ∧ 1 < r/(2-r) := by
  have hr0 : 0 < r := by linarith
  refine ⟨one_div_pos.mpr hr0, ?_, ?_⟩
  · exact (div_lt_one hr0).mpr hr
  · apply (one_lt_div (by linarith : 0 < 2-r)).mpr
    linarith

end
end LSV
