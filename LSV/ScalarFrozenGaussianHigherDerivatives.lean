import LSV.ScalarFrozenGaussianPolynomial

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarGaussianThird (m V z : ℝ) : ℝ :=
  (3*(z-m)/V^2-(z-m)^3/V^3)*gaussianPDFReal m (Real.toNNReal V) z

def scalarGaussianFourth (m V z : ℝ) : ℝ :=
  (3/V^2-6*(z-m)^2/V^3+(z-m)^4/V^4)*gaussianPDFReal m (Real.toNNReal V) z

theorem scalarGaussianSecond_hasDerivAt (m V z : ℝ) (hV : 0<V) :
    HasDerivAt (scalarGaussianSecond m V) (scalarGaussianThird m V z) z := by
  have hd := (((((hasDerivAt_id z).sub_const m).pow 2).div_const (V^2)).sub_const (1/V)).mul
    (scalarGaussian_hasDerivAt m V z hV)
  convert hd using 1
  · rfl
  · simp only [scalarGaussianThird,scalarGaussianFirst,Pi.pow_apply,Pi.sub_apply,id_eq,
      Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    ring

theorem scalarGaussianThird_hasDerivAt (m V z : ℝ) (hV : 0<V) :
    HasDerivAt (scalarGaussianThird m V) (scalarGaussianFourth m V z) z := by
  have hd := (((((hasDerivAt_id z).sub_const m).const_mul 3).div_const (V^2)).sub
    ((((hasDerivAt_id z).sub_const m).pow 3).div_const (V^3))).mul
    (scalarGaussian_hasDerivAt m V z hV)
  convert hd using 1
  · rfl
  · simp only [scalarGaussianFourth,scalarGaussianFirst,Pi.pow_apply,Pi.sub_apply,id_eq,
      Nat.cast_ofNat,Nat.reduceSub,mul_one]
    ring

theorem scalarGaussianSecond_deriv (m V : ℝ) (hV : 0<V) :
    deriv (scalarGaussianSecond m V)=scalarGaussianThird m V := by
  funext z
  exact (scalarGaussianSecond_hasDerivAt m V z hV).deriv

theorem scalarGaussianThird_deriv (m V : ℝ) (hV : 0<V) :
    deriv (scalarGaussianThird m V)=scalarGaussianFourth m V := by
  funext z
  exact (scalarGaussianThird_hasDerivAt m V z hV).deriv

theorem scalarGaussianThird_integrable (m V : ℝ) (hV : 0<V) :
    Integrable (scalarGaussianThird m V) := by
  have hi := (((scalarGaussian_polynomial_integrable 1 m V hV).const_mul 3).div_const (V^2)).add
    ((scalarGaussian_polynomial_integrable 3 m V hV).div_const (V^3))
  apply hi.mono' (by unfold scalarGaussianThird; fun_prop)
  refine ae_of_all _ (fun z=>?_)
  have h := mul_le_mul_of_nonneg_right (abs_sub (3*(z-m)/V^2) ((z-m)^3/V^3))
    (gaussianPDFReal_nonneg m (Real.toNNReal V) z)
  dsimp [scalarGaussianThird]
  rw [abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  convert h using 1
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos hV,abs_of_nonneg (by norm_num : (0:ℝ)≤3),pow_one]
  ring

theorem scalarGaussianFourth_integrable (m V : ℝ) (hV : 0<V) :
    Integrable (scalarGaussianFourth m V) := by
  have hi := ((((integrable_gaussianPDFReal m (Real.toNNReal V)).const_mul 3).div_const (V^2)).add
    (((scalarGaussian_polynomial_integrable 2 m V hV).const_mul 6).div_const (V^3))).add
    ((scalarGaussian_polynomial_integrable 4 m V hV).div_const (V^4))
  apply hi.mono' (by unfold scalarGaussianFourth; fun_prop)
  refine ae_of_all _ (fun z=>?_)
  have h := mul_le_mul_of_nonneg_right
    ((abs_add_le (3/V^2-6*(z-m)^2/V^3) ((z-m)^4/V^4)).trans
      (add_le_add (abs_sub (3/V^2) (6*(z-m)^2/V^3)) le_rfl))
    (gaussianPDFReal_nonneg m (Real.toNNReal V) z)
  dsimp [scalarGaussianFourth]
  rw [abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  convert h using 1
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos hV,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
  ring

/-- A bounded variance interval gives one bound for every mean and spatial
coordinate, including polynomial factors and inverse variance powers. -/
theorem scalarGaussian_polynomial_uniform_bound (n k : ℕ) (lo hi : ℝ) (hlo : 0<lo) :
    ∃ B : ℝ, 0≤B ∧ ∀ V∈Icc lo hi,∀ m z : ℝ,
      |z-m|^n/V^k*gaussianPDFReal m (Real.toNNReal V) z≤B := by
  let B := (Real.sqrt 2*scalarGaussianPolynomialConstant n)*(Real.sqrt hi)^n/
    Real.sqrt (4*Real.pi*lo)/lo^k
  refine ⟨B,?_,?_⟩
  · dsimp [B,scalarGaussianPolynomialConstant]
    positivity
  · intro V hV m z
    have hVp := hlo.trans_le hV.1
    have hp := scalarGaussian_polynomial_enlargement n m V z hVp
    have hg : gaussianPDFReal m (Real.toNNReal (2*V)) z≤1/Real.sqrt (4*Real.pi*lo) := by
      have h := gaussianPDFReal_uniform_bound m (Real.toNNReal (2*V)) (2*lo) (by positivity)
        (by rw [Real.coe_toNNReal _ (by positivity : 0≤2*V)]; linarith [hV.1]) z
      convert h using 1 <;> congr 2 <;> ring
    have hb : |z-m|^n*gaussianPDFReal m (Real.toNNReal V) z≤
        (Real.sqrt 2*scalarGaussianPolynomialConstant n)*(Real.sqrt hi)^n/Real.sqrt (4*Real.pi*lo) := by
      apply hp.trans
      have hn := scalarGaussianPolynomialConstant_pos n
      have hs := pow_le_pow_left₀ (Real.sqrt_nonneg V) (Real.sqrt_le_sqrt hV.2) n
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity : 0≤Real.sqrt 2*scalarGaussianPolynomialConstant n)) hg
        (gaussianPDFReal_nonneg _ _ _) (by positivity)
      simpa only [div_eq_mul_inv,one_mul] using h
    have hk : 0<lo^k := pow_pos hlo k
    have hvk := pow_le_pow_left₀ hlo.le hV.1 k
    have h := (div_le_div_of_nonneg_right hb (pow_nonneg hVp.le k)).trans
      (div_le_div_of_nonneg_left (by
        dsimp [scalarGaussianPolynomialConstant]
        positivity) hk hvk)
    convert h using 1 <;> (try dsimp [B]) <;> ring

theorem scalarGaussian_jets_uniform_bound (lo hi : ℝ) (hlo : 0<lo) :
    ∃ B : ℝ, 0≤B ∧ ∀ V∈Icc lo hi,∀ m z : ℝ,
      |gaussianPDFReal m (Real.toNNReal V) z|≤B ∧
      |scalarGaussianFirst m V z|≤B ∧ |scalarGaussianSecond m V z|≤B ∧
      |scalarGaussianThird m V z|≤B ∧ |scalarGaussianFourth m V z|≤B := by
  obtain ⟨B00,h00,b00⟩ := scalarGaussian_polynomial_uniform_bound 0 0 lo hi hlo
  obtain ⟨B11,h11,b11⟩ := scalarGaussian_polynomial_uniform_bound 1 1 lo hi hlo
  obtain ⟨B22,h22,b22⟩ := scalarGaussian_polynomial_uniform_bound 2 2 lo hi hlo
  obtain ⟨B01,h01,b01⟩ := scalarGaussian_polynomial_uniform_bound 0 1 lo hi hlo
  obtain ⟨B12,h12,b12⟩ := scalarGaussian_polynomial_uniform_bound 1 2 lo hi hlo
  obtain ⟨B33,h33,b33⟩ := scalarGaussian_polynomial_uniform_bound 3 3 lo hi hlo
  obtain ⟨B02,h02,b02⟩ := scalarGaussian_polynomial_uniform_bound 0 2 lo hi hlo
  obtain ⟨B23,h23,b23⟩ := scalarGaussian_polynomial_uniform_bound 2 3 lo hi hlo
  obtain ⟨B44,h44,b44⟩ := scalarGaussian_polynomial_uniform_bound 4 4 lo hi hlo
  refine ⟨B00+B11+B22+B01+3*B12+B33+3*B02+6*B23+B44,by positivity,?_⟩
  intro V hV m z
  have hVp := hlo.trans_le hV.1
  have hP := gaussianPDFReal_nonneg m (Real.toNNReal V) z
  have h₀ := b00 V hV m z
  have h₁ := b11 V hV m z
  have h₂ := b22 V hV m z
  have h₃ := b01 V hV m z
  have h₄ := b12 V hV m z
  have h₅ := b33 V hV m z
  have h₆ := b02 V hV m z
  have h₇ := b23 V hV m z
  have h₈ := b44 V hV m z
  simp only [pow_zero,pow_one,div_one,one_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hFirst : |scalarGaussianFirst m V z|≤B11 := by
    simpa only [scalarGaussianFirst,abs_mul,abs_div,abs_neg,abs_of_pos hVp,abs_of_nonneg hP] using h₁
  have hSecond : |scalarGaussianSecond m V z|≤B22+B01 := by
    have hh := mul_le_mul_of_nonneg_right (abs_sub ((z-m)^2/V^2) (1/V)) hP
    simp only [abs_div,abs_pow,abs_of_pos hVp,abs_one] at hh
    dsimp [scalarGaussianSecond]
    rw [abs_mul,abs_of_nonneg hP]
    exact hh.trans (by nlinarith)
  have hThird : |scalarGaussianThird m V z|≤3*B12+B33 := by
    have hh := mul_le_mul_of_nonneg_right (abs_sub (3*(z-m)/V^2) ((z-m)^3/V^3)) hP
    simp only [abs_div,abs_mul,abs_pow,abs_of_pos hVp,abs_of_nonneg (by norm_num : (0:ℝ)≤3)] at hh
    dsimp [scalarGaussianThird]
    rw [abs_mul,abs_of_nonneg hP]
    exact hh.trans (by
      convert add_le_add (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ)≤3)) h₅ using 1 <;> ring)
  have hFourth : |scalarGaussianFourth m V z|≤3*B02+6*B23+B44 := by
    have hh := mul_le_mul_of_nonneg_right
      ((abs_add_le (3/V^2-6*(z-m)^2/V^3) ((z-m)^4/V^4)).trans
        (add_le_add (abs_sub (3/V^2) (6*(z-m)^2/V^3)) le_rfl)) hP
    simp only [abs_div,abs_mul,abs_pow,abs_of_pos hVp,
      abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_of_nonneg (by norm_num : (0:ℝ)≤6)] at hh
    dsimp [scalarGaussianFourth]
    rw [abs_mul,abs_of_nonneg hP]
    exact hh.trans (by
      convert add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℝ)≤3))
        (mul_le_mul_of_nonneg_left h₇ (by norm_num : (0:ℝ)≤6))) h₈ using 1 <;> ring)
  rw [abs_of_nonneg hP]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end
end LSV
