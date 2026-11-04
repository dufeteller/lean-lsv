import LSV.ClosedWeakRootChain

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Sublinear powers can be integrated using only the dissipation budget.
This loses no admissible Sobolev exponent; only the constant is enlarged. -/
theorem nonnegative_rpow_le_one_add (x θ : ℝ) (hx : 0≤x) (hθ : 0≤θ) (hθ1 : θ≤1) :
    x^θ≤1+x := by
  by_cases hx1 : x≤1
  · exact (Real.rpow_le_rpow hx hx1 hθ).trans (by simpa using hx)
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hx1) hθ1).trans (by linarith)

/-- The same root-gradient estimate integrates over any finite time measure.
All budgets are integrals or a.e. bounds. In particular no pointwise bound on
the dissipation is assumed. -/
theorem integral_root_score_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (G E M J : Ω → ℝ) (C k a Q Jb B θ : ℝ)
    (hC : 0≤C) (hk : 0≤k) (ha : 0<a) (hQ : 0≤Q)
    (hθ : 0≤θ) (hθ1 : θ≤1)
    (hG : Integrable G μ) (hE : Integrable E μ)
    (hE0 : ∀ᵐ t ∂μ,0≤E t) (hM : ∀ᵐ t ∂μ,0≤M t ∧ M t≤Q)
    (hJ : ∀ᵐ t ∂μ,J t≤Jb) (hEB : (∫ t,E t ∂μ)≤B)
    (hb : ∀ᵐ t ∂μ,G t≤C*(J t+k*(E t/a)^θ*(M t)^(1-θ))) :
    (∫ t,G t ∂μ)≤C*(Jb*μ.real univ+k*Q^(1-θ)*(μ.real univ+B/a)) := by
  have hupper : Integrable (fun t => C*(Jb+k*Q^(1-θ)*(1+E t/a))) μ :=
    ((integrable_const Jb).add (((integrable_const (1:ℝ)).add (hE.div_const a)).const_mul
      (k*Q^(1-θ)))).const_mul C
  have hle : (∫ t,G t ∂μ)≤∫ t,C*(Jb+k*Q^(1-θ)*(1+E t/a)) ∂μ := by
    apply integral_mono_ae hG hupper
    filter_upwards [hb,hE0,hM,hJ] with t hb hEt hMt hJt
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hC
    have hpow := Real.rpow_le_rpow hMt.1 hMt.2 (by linarith : 0≤1-θ)
    have hsub := nonnegative_rpow_le_one_add (E t/a) θ (div_nonneg hEt ha.le) hθ hθ1
    have hprod := mul_le_mul hsub hpow (Real.rpow_nonneg hMt.1 _) (by positivity : 0≤1+E t/a)
    have hh := mul_le_mul_of_nonneg_left hprod hk
    nlinarith only [hh,hJt]
  have heq : (∫ t,C*(Jb+k*Q^(1-θ)*(1+E t/a)) ∂μ)=
      C*(Jb*μ.real univ+k*Q^(1-θ)*(μ.real univ+(∫ t,E t ∂μ)/a)) := by
    have hi : Integrable (fun t=>k*Q^(1-θ)*(1+E t/a)) μ :=
      ((integrable_const (1:ℝ)).add (hE.div_const a)).const_mul _
    rw [integral_const_mul,integral_add (integrable_const _) hi]
    rw [integral_const_mul,integral_add (integrable_const _) (hE.div_const a),integral_div]
    simp only [integral_const,smul_eq_mul,mul_one]
    ring
  rw [heq] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk (Real.rpow_nonneg hQ _))
  exact add_le_add_right (div_le_div_of_nonneg_right hEB ha.le) _

/-- Read the absolute r-power integral directly from an Lr conclusion. -/
theorem integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {r : ℝ} (hr : 0<r)
    (hf : MemLp f (ENNReal.ofReal r) μ) : Integrable (fun z=>|f z|^r) μ := by
  have hh := (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mpr hf
  simpa only [ENNReal.toReal_ofReal hr.le,Real.norm_eq_abs] using hh

end
end LSV
