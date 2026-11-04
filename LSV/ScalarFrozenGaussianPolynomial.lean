import LSV.ScalarFrozenGaussianDerivatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A deliberately nonoptimal constant, uniform in the Gaussian parameters. -/
def scalarGaussianPolynomialConstant (n : ℕ) : ℝ := 1+4^n*(n.factorial:ℝ)

theorem scalarGaussianPolynomialConstant_pos (n : ℕ) :
    0<scalarGaussianPolynomialConstant n := by
  dsimp [scalarGaussianPolynomialConstant]
  positivity

/-- Polynomial factors are absorbed by half of a Gaussian exponent. -/
theorem scalarGaussian_polynomial_absorption (n : ℕ) (u : ℝ) :
    |u|^n*Real.exp (-u^2/4)≤scalarGaussianPolynomialConstant n := by
  have hpol : |u|^n≤1+(u^2)^n := by
    have hsq := sq_nonneg (|u|^n-1)
    have he : (|u|^n)^2=(u^2)^n := by
      rw [← pow_mul, Nat.mul_comm n 2,pow_mul,sq_abs]
    nlinarith
  have he := Real.pow_div_factorial_le_exp (u^2/4) (by positivity) n
  have hfac : (0:ℝ)<(n.factorial:ℝ) := by positivity
  have he' : (u^2)^n≤(4:ℝ)^n*(n.factorial:ℝ)*Real.exp (u^2/4) := by
    have hh := (div_le_iff₀ hfac).mp he
    rw [div_pow] at hh
    have hpow : (0:ℝ)<(4:ℝ)^n := by positivity
    have hh' := (div_le_iff₀ hpow).mp hh
    nlinarith
  have hexp : Real.exp (u^2/4)*Real.exp (-u^2/4)=1 := by
    rw [← Real.exp_add]
    rw [show u^2/4+ -u^2/4=0 by ring,Real.exp_zero]
  have hsmall : Real.exp (-u^2/4)≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by norm_num))
  calc
    _ ≤ (1+(u^2)^n)*Real.exp (-u^2/4) :=
      mul_le_mul_of_nonneg_right hpol (Real.exp_pos _).le
    _ = Real.exp (-u^2/4)+(u^2)^n*Real.exp (-u^2/4) := by ring
    _ ≤ 1+((4:ℝ)^n*(n.factorial:ℝ)*Real.exp (u^2/4))*Real.exp (-u^2/4) :=
      add_le_add hsmall (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le)
    _ = _ := by rw [mul_assoc _ (Real.exp _) _,hexp,mul_one]; rfl

/-- Scale-free polynomial absorption, valid for every positive variance. -/
theorem scalarGaussian_scaled_polynomial_absorption (n : ℕ) (V z : ℝ) (hV : 0<V) :
    |z|^n*Real.exp (-z^2/(2*V))≤
      scalarGaussianPolynomialConstant n*(Real.sqrt V)^n*Real.exp (-z^2/(4*V)) := by
  have hS := Real.sqrt_pos.mpr hV
  have hS2 := Real.sq_sqrt hV.le
  let u := z/Real.sqrt V
  have he : u^2=z^2/V := by dsimp [u]; rw [div_pow,hS2]
  have hz : |z|^n=(Real.sqrt V)^n*|u|^n := by
    have hz' : z=Real.sqrt V*u := by dsimp [u]; field_simp
    rw [hz',abs_mul,abs_of_pos hS,mul_pow]
  have he1 : -z^2/(2*V)=(-u^2/4)+(-z^2/(4*V)) := by rw [he]; ring
  have hh := scalarGaussian_polynomial_absorption n u
  rw [hz,he1,Real.exp_add]
  calc
    _ = (Real.sqrt V)^n*(|u|^n*Real.exp (-u^2/4))*Real.exp (-z^2/(4*V)) := by ring
    _ ≤ (Real.sqrt V)^n*scalarGaussianPolynomialConstant n*Real.exp (-z^2/(4*V)) := by
      gcongr
    _ = _ := by ring

/-- All powers of the centred coordinate times the Gaussian are integrable. -/
theorem scalarGaussian_polynomial_integrable (n : ℕ) (m V : ℝ) (hV : 0<V) :
    Integrable (fun z=>|z-m|^n*gaussianPDFReal m (Real.toNNReal V) z) := by
  have hi : Integrable (fun z : ℝ=>|z-m|^n) (gaussianReal m (Real.toNNReal V)) := by
    by_cases hn : n=0
    · simp [hn]
    · have hp : MemLp (fun z : ℝ=>z-m) (n:ℝ≥0∞) (gaussianReal m (Real.toNNReal V)) :=
        (memLp_id_gaussianReal' (n:ℝ≥0∞) (by simp)).sub (memLp_const m)
      simpa only [Real.norm_eq_abs] using hp.integrable_norm_pow hn
  rw [gaussianReal_of_var_ne_zero m (ne_of_gt (Real.toNNReal_pos.mpr hV))] at hi
  have hh := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF m (Real.toNNReal V))
    (ae_of_all _ (fun _=>gaussianPDF_lt_top))).mp hi
  simpa only [toReal_gaussianPDF,smul_eq_mul,mul_comm] using hh

/-- A Gaussian with doubled variance absorbs any fixed polynomial, with
the exact parabolic scaling and constants independent of mean and variance. -/
theorem scalarGaussian_polynomial_enlargement (n : ℕ) (m V z : ℝ) (hV : 0<V) :
    |z-m|^n*gaussianPDFReal m (Real.toNNReal V) z≤
      (Real.sqrt 2*scalarGaussianPolynomialConstant n)*(Real.sqrt V)^n*
        gaussianPDFReal m (Real.toNNReal (2*V)) z := by
  have h := mul_le_mul_of_nonneg_left
    (scalarGaussian_scaled_polynomial_absorption n V (z-m) hV)
    (inv_nonneg.mpr (Real.sqrt_nonneg (2*Real.pi*V)))
  have h2 : Real.sqrt (2:ℝ)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs : Real.sqrt (2*Real.pi*(2*V))=Real.sqrt 2*Real.sqrt (2*Real.pi*V) := by
    rw [show 2*Real.pi*(2*V)=2*(2*Real.pi*V) by ring,Real.sqrt_mul (by norm_num)]
  simp only [gaussianPDFReal,Real.coe_toNNReal _ hV.le,
    Real.coe_toNNReal _ (by positivity : 0≤2*V),hs,mul_inv_rev]
  convert h using 1
  · ring
  · rw [show 2*(2*V)=4*V by ring]
    field_simp
    <;> ring

theorem scalarGaussianFirst_integrable (m V : ℝ) (hV : 0<V) :
    Integrable (scalarGaussianFirst m V) := by
  have hi := (scalarGaussian_polynomial_integrable 1 m V hV).div_const V
  apply hi.mono' (by unfold scalarGaussianFirst; fun_prop)
  refine ae_of_all _ (fun z=>?_)
  dsimp [scalarGaussianFirst]
  simp only [Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_of_pos hV,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),pow_one]
  exact le_of_eq (by ring)

theorem scalarGaussianSecond_integrable (m V : ℝ) (hV : 0<V) :
    Integrable (scalarGaussianSecond m V) := by
  have hi := ((scalarGaussian_polynomial_integrable 2 m V hV).div_const (V^2)).add
    ((integrable_gaussianPDFReal m (Real.toNNReal V)).div_const V)
  apply hi.mono' (by unfold scalarGaussianSecond; fun_prop)
  refine ae_of_all _ (fun z=>?_)
  have ha := abs_sub ((z-m)^2/V^2) (1/V)
  have hh := mul_le_mul_of_nonneg_right ha (gaussianPDFReal_nonneg m (Real.toNNReal V) z)
  dsimp [scalarGaussianSecond]
  rw [abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  convert hh using 1
  simp only [abs_of_nonneg (div_nonneg (sq_nonneg (z-m)) (sq_nonneg V)),
    abs_of_nonneg (div_nonneg zero_le_one hV.le),sq_abs]
  ring

theorem scalarGaussianFirst_enlargement (m V z : ℝ) (hV : 0<V) :
    |scalarGaussianFirst m V z|≤
      (Real.sqrt 2*scalarGaussianPolynomialConstant 1)/Real.sqrt V*
        gaussianPDFReal m (Real.toNNReal (2*V)) z := by
  have h := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 1 m V z hV) hV.le
  have hs := Real.sq_sqrt hV.le
  have hn := (Real.sqrt_pos.mpr hV).ne'
  simp only [pow_one] at h
  dsimp [scalarGaussianFirst]
  rw [abs_mul,abs_div,abs_neg,abs_of_pos hV,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  convert h using 1
  · ring
  · field_simp
    rw [hs]

theorem scalarGaussianSecond_enlargement (m V z : ℝ) (hV : 0<V) :
    |scalarGaussianSecond m V z|≤
      (Real.sqrt 2*(scalarGaussianPolynomialConstant 2+scalarGaussianPolynomialConstant 0))/V*
        gaussianPDFReal m (Real.toNNReal (2*V)) z := by
  have h2 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 2 m V z hV) (sq_nonneg V)
  have h0 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 0 m V z hV) hV.le
  have ha := abs_sub ((z-m)^2/V^2) (1/V)
  have hh := mul_le_mul_of_nonneg_right ha (gaussianPDFReal_nonneg m (Real.toNNReal V) z)
  have hs := Real.sq_sqrt hV.le
  dsimp [scalarGaussianSecond]
  rw [abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  calc
    _ ≤ ((z-m)^2/V^2+1/V)*gaussianPDFReal m (Real.toNNReal V) z := by
      simpa only [abs_of_nonneg (div_nonneg (sq_nonneg (z-m)) (sq_nonneg V)),
        abs_of_nonneg (div_nonneg zero_le_one hV.le)] using hh
    _ = (|z-m|^2*gaussianPDFReal m (Real.toNNReal V) z)/V^2+
        (|z-m|^0*gaussianPDFReal m (Real.toNNReal V) z)/V := by rw [sq_abs]; ring
    _ ≤ _ := (add_le_add h2 h0).trans_eq (by simp only [hs,pow_zero,mul_one]; field_simp)

end
end LSV
