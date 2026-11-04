import LSV.ScalarFrozenGaussianDerivatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Explicit positive coefficient of the near-diagonal lower estimate.
It depends only on ellipticity, the time horizon and the chosen radius. -/
def scalarFrozenNearDiagonalConstant (lo hi T r : ℝ) : ℝ :=
  Real.exp (-((r+hi*Real.sqrt T/2)^2)/(2*lo))/Real.sqrt (2*Real.pi*hi)

theorem scalarFrozenNearDiagonalConstant_pos (lo hi T r : ℝ) (hhi : 0<hi) :
    0<scalarFrozenNearDiagonalConstant lo hi T r := by
  unfold scalarFrozenNearDiagonalConstant
  positivity

/-- A genuine lower bound for the explicit terminal-frozen Gaussian. This
does not yet assert a lower bound for the variable-coefficient diffusion. -/
theorem scalarGaussian_near_diagonal_lower (lo hi T r τ V x y : ℝ)
    (hlo : 0<lo) (hr : 0≤r) (hτ : 0<τ) (hτT : τ≤T)
    (hVlo : lo*τ≤V) (hVhi : V≤hi*τ) (hxy : |x-y|≤r*Real.sqrt τ) :
    scalarFrozenNearDiagonalConstant lo hi T r/Real.sqrt τ≤
      gaussianPDFReal (y+V/2) (Real.toNNReal V) x := by
  have hV : 0<V := (mul_pos hlo hτ).trans_le hVlo
  have hhi : 0<hi := (mul_pos_iff.mp (hV.trans_le hVhi)).elim (fun h=>h.1)
    (fun h=>False.elim (not_lt_of_ge hτ.le h.2))
  let R := r+hi*Real.sqrt T/2
  have hR : 0≤R := by dsimp [R]; positivity
  have hsτ := Real.sqrt_pos.mpr hτ
  have hτsq := Real.sq_sqrt hτ.le
  have hτroot : τ≤Real.sqrt T*Real.sqrt τ := by
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτT) hsτ.le
    nlinarith
  have habs : |x-(y+V/2)|≤R*Real.sqrt τ := by
    have h1 : |x-(y+V/2)|≤|x-y|+V/2 := by
      calc
        _ = |(x-y)-V/2| := congrArg abs (by ring)
        _ ≤ |x-y|+|V/2| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (by positivity : 0≤V/2)]
    have h2 := mul_le_mul_of_nonneg_left hτroot hhi.le
    dsimp [R]
    nlinarith
  have hsq : (x-(y+V/2))^2≤R^2*τ := by
    have h := (sq_le_sq₀ (abs_nonneg (x-(y+V/2))) (mul_nonneg hR hsτ.le)).mpr habs
    simpa only [sq_abs,mul_pow,hτsq] using h
  have hratio : (x-(y+V/2))^2/(2*V)≤R^2/(2*lo) := by
    calc
      _ ≤ R^2*τ/(2*V) := div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ R^2*τ/(2*(lo*τ)) := div_le_div_of_nonneg_left
        (mul_nonneg (sq_nonneg R) hτ.le) (by positivity) (by nlinarith)
      _ = _ := by field_simp
  have hexp : Real.exp (-R^2/(2*lo))≤Real.exp (-(x-(y+V/2))^2/(2*V)) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg hratio
  have hnorm : (Real.sqrt (2*Real.pi*(hi*τ)))⁻¹≤(Real.sqrt (2*Real.pi*V))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVhi (by positivity)))
  have h := mul_le_mul hnorm hexp (Real.exp_pos _).le (by positivity)
  have hs : Real.sqrt (2*Real.pi*(hi*τ))=
      Real.sqrt (2*Real.pi*hi)*Real.sqrt τ := by
    rw [show 2*Real.pi*(hi*τ)=(2*Real.pi*hi)*τ by ring,Real.sqrt_mul (by positivity)]
  rw [hs] at h
  simpa [gaussianPDFReal,Real.coe_toNNReal _ hV.le,scalarFrozenNearDiagonalConstant,R,
    div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

theorem scalarTerminalFrozenGaussian_near_diagonal_lower
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x y lo hi T r : ℝ)
    (hst : s<t) (hlo : 0<lo) (hr : 0≤r) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,lo≤a (u,y) ∧ a (u,y)≤hi)
    (hxy : |x-y|≤r*Real.sqrt (t-s)) :
    scalarFrozenNearDiagonalConstant lo hi T r/Real.sqrt (t-s)≤
      scalarTerminalFrozenGaussian a s t x y := by
  have hA := scalarFrozenVariance_bounds a ha s t y lo hi hst.le hb
  exact scalarGaussian_near_diagonal_lower lo hi T r (t-s) (scalarFrozenVariance a s t y) x y
    hlo hr (sub_pos.mpr hst) hT hA.1 hA.2 hxy

end
end LSV
