import LSV.PlanarEulerNormalizedCoefficients

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Bounded elliptic matrix entries put the actual three Cholesky
parameters in a common nondegenerate compact range. -/
theorem planarCholesky_uniform_parameter_bounds (A C E ε K : ℝ)
    (hε : 0 < ε) (hK : 0 ≤ K)
    (hA : ‖A‖ ≤ K) (hC : ‖C‖ ≤ K) (hE : ‖E‖ ≤ K)
    (hell : ∀u v : ℝ, ε*(u^2+v^2) ≤ A*u^2+2*C*u*v+E*v^2) :
    Real.sqrt ε ≤ planarCholesky A C E 0 ∧
    planarCholesky A C E 0 ≤ Real.sqrt K ∧
    ‖planarCholesky A C E 1‖ ≤ K / Real.sqrt ε ∧
    Real.sqrt ε ≤ planarCholesky A C E 2 ∧
    planarCholesky A C E 2 ≤ Real.sqrt K := by
  have hp := planar_elliptic_pivots A C E ε hε hell
  have hAp : 0 < A := hε.trans_le hp.1
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hAp
  have hAle : A ≤ K := (le_abs_self A).trans (by simpa [Real.norm_eq_abs] using hA)
  have hEle : E ≤ K := (le_abs_self E).trans (by simpa [Real.norm_eq_abs] using hE)
  have hslow : Real.sqrt ε ≤ Real.sqrt A := Real.sqrt_le_sqrt hp.1
  have hquot : ‖C / Real.sqrt A‖ ≤ K / Real.sqrt ε := by
    rw [norm_div, Real.norm_of_nonneg hsA.le]
    exact (div_le_div_of_nonneg_right hC hsA.le).trans
      (div_le_div_of_nonneg_left hK hsε hslow)
  change Real.sqrt ε ≤ Real.sqrt A ∧ Real.sqrt A ≤ Real.sqrt K ∧
    ‖C / Real.sqrt A‖ ≤ K / Real.sqrt ε ∧
    Real.sqrt ε ≤ Real.sqrt (E-C^2/A) ∧ Real.sqrt (E-C^2/A) ≤ Real.sqrt K
  exact ⟨hslow, Real.sqrt_le_sqrt hAle, hquot, Real.sqrt_le_sqrt hp.2,
    Real.sqrt_le_sqrt (by
      have : 0 ≤ C^2/A := by positivity
      linarith)⟩

namespace PlanarCoefficientField

/-- The normalized Gaussian mean stays bounded on the real time horizon.
The restriction on the mesh is explicit, rather than hidden in the
compact parameter assertion for the drift and covariance averages. -/
theorem eulerAveragedDrift_gaussian_mean_bound (d : PlanarCoefficientField)
    (t h T K : ℝ) (hh : 0 < h) (hhT : h ≤ T) (hK : 0 ≤ K)
    (hb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i x, ‖d.drift i (s,x)‖ ≤ K)
    (i : Fin 2) (x : ℝ × ℝ) :
    ‖Real.sqrt h * d.eulerAveragedDrift t h i x‖ ≤ Real.sqrt T * K := by
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg h)]
  exact mul_le_mul (Real.sqrt_le_sqrt hhT)
    (d.eulerAveragedDrift_bound t h K hh hb i x) (norm_nonneg _) (Real.sqrt_nonneg T)

/-- All positive-time cell averages have the same ellipticity and
parameter range. In particular no inverse power of the mesh enters
the bounds for the normalized Cholesky parameters. -/
theorem eulerAveragedCovariance_parameter_bounds (d : PlanarCoefficientField)
    (t h ε K : ℝ) (hh : 0 < h) (hε : 0 < ε) (hK : 0 ≤ K)
    (hb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i x, ‖d.covariance i (s,x)‖ ≤ K)
    (hell : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀x, ∀u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,x)*u^2+2*d.covariance 1 (s,x)*u*v+
        d.covariance 2 (s,x)*v^2) (x : ℝ × ℝ) :
    let L := planarCholesky (d.eulerAveragedCovariance t h 0 x)
      (d.eulerAveragedCovariance t h 1 x) (d.eulerAveragedCovariance t h 2 x)
    Real.sqrt ε ≤ L 0 ∧ L 0 ≤ Real.sqrt K ∧ ‖L 1‖ ≤ K / Real.sqrt ε ∧
      Real.sqrt ε ≤ L 2 ∧ L 2 ≤ Real.sqrt K := by
  exact planarCholesky_uniform_parameter_bounds _ _ _ ε K hε hK
    (d.eulerAveragedCovariance_bound t h K hh hb 0 x)
    (d.eulerAveragedCovariance_bound t h K hh hb 1 x)
    (d.eulerAveragedCovariance_bound t h K hh hb 2 x)
    (d.eulerAveragedCovariance_elliptic t h ε K hh hb hell x)

end PlanarCoefficientField
end
end LSV
