import LSV.PlanarAdjointGaussianTaylor

open MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- The actual whitened quadratic form of the triangular density. -/
def planarGaussianQuadratic (mx my a b c : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((z.1-mx)/a)^2 + ((z.2-my-b*((z.1-mx)/a))/c)^2

/-- Algebraic exponential form of the actual triangular probability
density. The normalization is kept explicit, including both pivots. -/
theorem planarTriangularGaussianDensity_eq_quadratic
    (mx my a b c : ℝ) (ha : 0<a) (hc : 0<c) (z : ℝ × ℝ) :
    planarTriangularGaussianDensity mx my a b c z =
      ((2*Real.pi)⁻¹*a⁻¹*c⁻¹) * Real.exp (-planarGaussianQuadratic mx my a b c z/2) := by
  have hs (v : ℝ) (hv : 0<v) : Real.sqrt (2*Real.pi*v^2)=Real.sqrt (2*Real.pi)*v := by
    rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi), Real.sqrt_sq_eq_abs, abs_of_pos hv]
  have hπ : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have he : -(z.1-mx)^2/(2*a^2) + -(z.2-(my+b*((z.1-mx)/a)))^2/(2*c^2) =
      -planarGaussianQuadratic mx my a b c z/2 := by
    unfold planarGaussianQuadratic
    field_simp
    ring
  unfold planarTriangularGaussianDensity gaussianPDFReal
  simp only [Real.coe_toNNReal _ (sq_nonneg _), hs a ha, hs c hc]
  rw [show (Real.sqrt (2*Real.pi)*a)⁻¹*Real.exp (-(z.1-mx)^2/(2*a^2))*
      ((Real.sqrt (2*Real.pi)*c)⁻¹*Real.exp (-(z.2-(my+b*((z.1-mx)/a)))^2/(2*c^2))) =
      ((Real.sqrt (2*Real.pi)*a)⁻¹* ((Real.sqrt (2*Real.pi)*c)⁻¹)) *
        (Real.exp (-(z.1-mx)^2/(2*a^2))*Real.exp (-(z.2-(my+b*((z.1-mx)/a)))^2/(2*c^2))) by ring]
  rw [←Real.exp_add, he]
  congr 1
  have hsq : (Real.sqrt (2*Real.pi))^2=2*Real.pi := Real.sq_sqrt (by positivity)
  field_simp
  nlinarith

/-- Uniform coercivity of the real whitening quadratic form. No
derivative estimate is used; only bounded parameters and positive pivots
are needed. A deliberately loose constant handles the product norm. -/
theorem planarGaussianQuadratic_coercive (mx my a b c M : ℝ)
    (ha : 0<a) (hc : 0<c) (hM : 0≤M)
    (hmx : |mx|≤M) (hmy : |my|≤M) (haM : |a|≤M)
    (hbM : |b|≤M) (hcM : |c|≤M) (z : ℝ × ℝ) :
    ‖z‖^2 ≤ 3*(1+M)^2*(1+planarGaussianQuadratic mx my a b c z) := by
  let u := (z.1-mx)/a
  let v := (z.2-my-b*u)/c
  have hx : z.1=mx+a*u := by dsimp [u]; field_simp; ring
  have hy : z.2=my+b*u+c*v := by dsimp [v]; field_simp; ring
  have hzu : |z.1|≤M*(1+|u|+|v|) := by
    calc
      |z.1| = |mx+a*u| := congrArg abs hx
      _ ≤ |mx|+|a| * |u| := by simpa only [abs_mul] using abs_add_le mx (a*u)
      _ ≤ M+M*|u| := add_le_add hmx (mul_le_mul_of_nonneg_right haM (abs_nonneg _))
      _ ≤ M*(1+|u|+|v|) := by nlinarith [mul_nonneg hM (abs_nonneg v)]
  have hzv : |z.2|≤M*(1+|u|+|v|) := by
    calc
      |z.2| = |my+b*u+c*v| := congrArg abs hy
      _ ≤ |my|+|b| * |u|+|c| * |v| := by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans_eq (by rw [abs_mul])) (by rw [abs_mul]))
      _ ≤ M+M*|u|+M*|v| := add_le_add
        (add_le_add hmy (mul_le_mul_of_nonneg_right hbM (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right hcM (abs_nonneg _))
      _ = M*(1+|u|+|v|) := by ring
  have hz : ‖z‖ ≤ (1+M)*(1+|u|+|v|) := by
    have hmax : ‖z‖≤M*(1+|u|+|v|) := max_le hzu hzv
    exact hmax.trans (by nlinarith [abs_nonneg u,abs_nonneg v])
  have hs : (1+|u|+|v|)^2≤3*(1+u^2+v^2) := by
    nlinarith [sq_nonneg (1-|u|),sq_nonneg (1-|v|),sq_nonneg (|u|-|v|),
      sq_abs u,sq_abs v]
  have hsq : ‖z‖^2 ≤ ((1+M)*(1+|u|+|v|))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (1+M))
  change ‖z‖^2 ≤ 3*(1+M)^2*(1+(u^2+v^2))
  nlinarith

/-- The exponential part has a genuine integrable Gaussian tail,
uniform over a bounded set of triangular parameters. -/
theorem planarGaussianQuadratic_exp_envelope (mx my a b c M : ℝ)
    (ha : 0<a) (hc : 0<c) (hM : 0≤M)
    (hmx : |mx|≤M) (hmy : |my|≤M) (haM : |a|≤M)
    (hbM : |b|≤M) (hcM : |c|≤M) (z : ℝ × ℝ) :
    Real.exp (-planarGaussianQuadratic mx my a b c z/2) ≤
      Real.exp (1/2) * Real.exp (-(1/(6*(1+M)^2))*‖z‖^2) := by
  have hq := planarGaussianQuadratic_coercive mx my a b c M ha hc hM hmx hmy haM hbM hcM z
  have hp : 0 < 6*(1+M)^2 := by positivity
  have hdiv : ‖z‖^2/(6*(1+M)^2) ≤ (1+planarGaussianQuadratic mx my a b c z)/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he : -(1/(6*(1+M)^2))*‖z‖^2 = -(‖z‖^2/(6*(1+M)^2)) := by ring
  rw [he]
  linarith

end
end LSV
