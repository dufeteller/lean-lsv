import LSV.OriginalPriceDependentCoefficients

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Exponentiation preserves both periods of the constructed logarithm. -/
theorem originalVarianceApproximation_periodic (T : ℝ) (ell : CoefficientSpace → ℝ) (n : ℕ) :
    (∀ t y, Function.Periodic (fun x => originalVarianceApproximation T n ell (t,(x,y)))
      (2*driftTorusRadius n)) ∧
    (∀ t x, Function.Periodic (fun y => originalVarianceApproximation T n ell (t,(x,y)))
      (2*driftTorusRadius n)) := by
  constructor
  · intro t y x
    exact congrArg Real.exp (periodicSpaceTimeCoefficient_periodic_x n
      (extendedSpaceTimeCoefficient T ell) t y x)
  · intro t x y
    exact congrArg Real.exp (periodicSpaceTimeCoefficient_periodic_y n
      (extendedSpaceTimeCoefficient T ell) t x y)

/-- On each fixed torus the variance is bounded above and away from zero,
uniformly in time. These bounds depend on n and are conclusions, not added
lower or upper bounds on the original variance. -/
theorem originalVarianceApproximation_fixed_bounds (T : ℝ) (ell : CoefficientSpace → ℝ)
    (hm : Measurable ell)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2) :
    ∀ n, ∃ c C : ℝ, 0 < c ∧ ∀ z,
      c ≤ originalVarianceApproximation T n ell z ∧ originalVarianceApproximation T n ell z ≤ C := by
  obtain ⟨B,-,hb⟩ := (originalLogVarianceApproximation_properties T ell hm hg).2.2.2.1 1 (by norm_num)
  intro n
  let K := B+(driftTorusRadius n)^2
  refine ⟨Real.exp (-K),Real.exp K,Real.exp_pos _,?_⟩
  intro z
  obtain ⟨x,y,hx,hy,-,heq⟩ := periodicSpaceTimeCoefficient_centered n (extendedSpaceTimeCoefficient T ell) z
  have hlog : |originalLogVarianceApproximation T n ell z| ≤ K := by
    change |periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T ell) z| ≤ K
    rw [heq]
    have h := hb n (z.1,(x,y))
    have hR := driftTorusRadius_pos n
    change |originalLogVarianceApproximation T n ell (z.1,(x,y))| ≤ B+1*y^2 at h
    unfold originalLogVarianceApproximation at h
    dsimp [K]
    nlinarith [sq_abs y,abs_nonneg y]
  exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hlog).1]),
    Real.exp_le_exp.mpr (abs_le.mp hlog).2⟩

/-- In particular, the two derivatives estimated for ell_n really are the
derivatives of log V_n used by the entropy calculation. -/
theorem originalVarianceApproximation_log (T : ℝ) (n : ℕ) (ell : CoefficientSpace → ℝ) :
    (fun z => Real.log (originalVarianceApproximation T n ell z)) = originalLogVarianceApproximation T n ell := by
  funext z
  exact Real.log_exp _

theorem originalVarianceApproximation_log_derivative (T : ℝ) (n : ℕ)
    (ell : CoefficientSpace → ℝ) (z v : CoefficientSpace) :
    fderiv ℝ (fun w => Real.log (originalVarianceApproximation T n ell w)) z v =
      fderiv ℝ (originalLogVarianceApproximation T n ell) z v := by
  rw [originalVarianceApproximation_log]

end
end LSV
