import LSV.ScalarFrozenGaussianPolynomial

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarGaussian_shift_distance (V x y : ℝ) (hV : 0≤V) :
    |x-y|≤|x-(y+V/2)|+V/2 := by
  calc
    _ = |(x-(y+V/2))+V/2| := congrArg abs (by ring)
    _ ≤ |x-(y+V/2)|+|V/2| := abs_add_le _ _
    _ = _ := by rw [abs_of_nonneg (by positivity : 0≤V/2)]

/-- The source-terminal displacement removes the first derivative's
singularity, up to the bounded drift displacement. -/
theorem scalarGaussianFirst_weighted_enlargement (V x y : ℝ) (hV : 0<V) :
    |x-y| * |scalarGaussianFirst (y+V/2) V x|≤
      Real.sqrt 2*(scalarGaussianPolynomialConstant 2+
        scalarGaussianPolynomialConstant 1*Real.sqrt V/2)*
          gaussianPDFReal (y+V/2) (Real.toNNReal (2*V)) x := by
  let m := y+V/2
  let P := gaussianPDFReal m (Real.toNNReal V) x
  let Q := gaussianPDFReal m (Real.toNNReal (2*V)) x
  have h2 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 2 m V x hV) hV.le
  have h1 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 1 m V x hV) (by norm_num : (0:ℝ)≤2)
  have hs := Real.sq_sqrt hV.le
  have hp : 0≤P := gaussianPDFReal_nonneg _ _ _
  have hd := mul_le_mul_of_nonneg_right (scalarGaussian_shift_distance V x y hV.le)
    (mul_nonneg (div_nonneg (abs_nonneg (x-m)) hV.le) hp)
  dsimp [scalarGaussianFirst]
  rw [abs_mul,abs_div,abs_neg,abs_of_pos hV,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  calc
    _ ≤ (|x-m|+V/2)*(|x-m|/V*P) := hd
    _ = (|x-m|^2*P)/V+(|x-m| * P)/2 := by field_simp
    _ ≤ _ := (add_le_add h2 (by simpa only [pow_one] using h1)).trans_eq (by
      simp only [hs,pow_one]
      dsimp [m,P,Q]
      field_simp)

/-- The displacement removes one half-power from the second derivative's
parabolic singularity. The constants are independent of V, x and y. -/
theorem scalarGaussianSecond_weighted_enlargement (V x y : ℝ) (hV : 0<V) :
    |x-y| * |scalarGaussianSecond (y+V/2) V x|≤
      Real.sqrt 2*((scalarGaussianPolynomialConstant 3+scalarGaussianPolynomialConstant 1)/
        Real.sqrt V+(scalarGaussianPolynomialConstant 2+scalarGaussianPolynomialConstant 0)/2)*
          gaussianPDFReal (y+V/2) (Real.toNNReal (2*V)) x := by
  let m := y+V/2
  let P := gaussianPDFReal m (Real.toNNReal V) x
  let Q := gaussianPDFReal m (Real.toNNReal (2*V)) x
  have h3 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 3 m V x hV) (sq_nonneg V)
  have h1 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 1 m V x hV) hV.le
  have h2 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 2 m V x hV) (by positivity : 0≤2*V)
  have h0 := div_le_div_of_nonneg_right
    (scalarGaussian_polynomial_enlargement 0 m V x hV) (by norm_num : (0:ℝ)≤2)
  have hp : 0≤P := gaussianPDFReal_nonneg _ _ _
  have hb : |scalarGaussianSecond m V x|≤((|x-m|^2)/V^2+1/V)*P := by
    dsimp [scalarGaussianSecond,P]
    rw [abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg _ _ _)
    have hh := abs_sub ((x-m)^2/V^2) (1/V)
    rw [abs_of_nonneg (div_nonneg (sq_nonneg (x-m)) (sq_nonneg V)),
      abs_of_nonneg (div_nonneg zero_le_one hV.le)] at hh
    simpa only [sq_abs] using hh
  have hdom : 0≤((|x-m|^2)/V^2+1/V)*P := by positivity
  calc
    _ ≤ |x-y| * (((|x-m|^2)/V^2+1/V)*P) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ ≤ (|x-m|+V/2)*(((|x-m|^2)/V^2+1/V)*P) :=
      mul_le_mul_of_nonneg_right (scalarGaussian_shift_distance V x y hV.le) hdom
    _ = (|x-m|^3*P)/V^2+(|x-m| * P)/V+(|x-m|^2*P)/(2*V)+P/2 := by
      field_simp; ring
    _ ≤ _ := (add_le_add (add_le_add (add_le_add h3 (by simpa only [pow_one] using h1)) h2)
      (by simpa only [pow_zero,one_mul,mul_one] using h0)).trans_eq (by
        have hs := Real.sq_sqrt hV.le
        have hn := (Real.sqrt_pos.mpr hV).ne'
        dsimp [m,P,Q]
        field_simp
        ring_nf
        simp only [show (Real.sqrt V)^3=Real.sqrt V*V by rw [pow_succ,hs,mul_comm],
          show (Real.sqrt V)^2=V from hs,
          show (Real.sqrt V)^4=V^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hs]]
        ring)

end
end LSV
