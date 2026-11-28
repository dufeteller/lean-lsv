import LSV.PlanarEulerAdjointRescaling

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Cholesky factorization commutes with a positive parabolic scaling.
This is an identity of the explicit three entries, including the Schur
complement; no replacement by an averaged diffusion root is involved. -/
theorem planarCholesky_parabolic_scale (A C E r : ℝ) (hr : 0 < r) (i : Fin 3) :
    planarCholesky (r ^ 2 * A) (r ^ 2 * C) (r ^ 2 * E) i =
      r * planarCholesky A C E i := by
  have hs : Real.sqrt (r ^ 2 * A) = r * Real.sqrt A := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hschur : r ^ 2 * E - (r ^ 2 * C) ^ 2 / (r ^ 2 * A) =
      r ^ 2 * (E - C ^ 2 / A) := by
    by_cases hA : A = 0
    · simp [hA]
    · field_simp
      <;> ring
  fin_cases i
  · exact hs
  · change (r ^ 2 * C) / Real.sqrt (r ^ 2 * A) = r * (C / Real.sqrt A)
    rw [hs]
    by_cases hA : Real.sqrt A = 0
    · simp [hA]
    · field_simp
      <;> ring
  · change Real.sqrt (r ^ 2 * E - (r ^ 2 * C) ^ 2 / (r ^ 2 * A)) =
      r * Real.sqrt (E - C ^ 2 / A)
    rw [hschur, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, abs_of_pos hr]

theorem planarCholesky_normalized (A C E h : ℝ) (hh : 0 < h) (i : Fin 3) :
    planarCholesky A C E i / Real.sqrt h =
      planarCholesky (A / h) (C / h) (E / h) i := by
  have hs := Real.sqrt_pos.mpr hh
  have hcancel (u : ℝ) : h * (u / h) = u := by field_simp
  have he := planarCholesky_parabolic_scale (A / h) (C / h) (E / h)
    (Real.sqrt h) hs i
  rw [Real.sq_sqrt hh.le, hcancel, hcancel, hcancel] at he
  rw [he]
  field_simp

namespace PlanarCoefficientField

/-- The genuine cell averages; Borel time coefficients are integrated
before the covariance matrix is factorized. -/
def eulerAveragedDrift (d : PlanarCoefficientField) (t h : ℝ) (i : Fin 2)
    (x : ℝ × ℝ) : ℝ := planarCellIntegral (d.drift i) t h x / h

def eulerAveragedCovariance (d : PlanarCoefficientField) (t h : ℝ) (i : Fin 3)
    (x : ℝ × ℝ) : ℝ := planarCellIntegral (d.covariance i) t h x / h

theorem eulerAveragedDrift_measurable (d : PlanarCoefficientField)
    (t h : ℝ) (i : Fin 2) : Measurable (d.eulerAveragedDrift t h i) :=
  (planarCellIntegral_measurable _ (d.drift_measurable i) t h).div_const h

theorem eulerAveragedCovariance_measurable (d : PlanarCoefficientField)
    (t h : ℝ) (i : Fin 3) : Measurable (d.eulerAveragedCovariance t h i) :=
  (planarCellIntegral_measurable _ (d.covariance_measurable i) t h).div_const h

theorem eulerAveragedDrift_bound (d : PlanarCoefficientField)
    (t h K : ℝ) (hh : 0 < h)
    (hb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i x, ‖d.drift i (s,x)‖ ≤ K)
    (i : Fin 2) (x : ℝ × ℝ) : ‖d.eulerAveragedDrift t h i x‖ ≤ K := by
  change ‖planarCellIntegral (d.drift i) t h x / h‖ ≤ K
  rw [norm_div, Real.norm_of_nonneg hh.le]
  apply (div_le_iff₀ hh).mpr
  simpa only [mul_comm] using planarCellIntegral_norm_bound (d.drift i) t h K hh.le
    (hb.mono (fun s hs => hs i)) x

theorem eulerAveragedCovariance_bound (d : PlanarCoefficientField)
    (t h K : ℝ) (hh : 0 < h)
    (hb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i x, ‖d.covariance i (s,x)‖ ≤ K)
    (i : Fin 3) (x : ℝ × ℝ) : ‖d.eulerAveragedCovariance t h i x‖ ≤ K := by
  change ‖planarCellIntegral (d.covariance i) t h x / h‖ ≤ K
  rw [norm_div, Real.norm_of_nonneg hh.le]
  apply (div_le_iff₀ hh).mpr
  simpa only [mul_comm] using planarCellIntegral_norm_bound (d.covariance i) t h K hh.le
    (hb.mono (fun s hs => hs i)) x

/-- Dividing the cell-integrated covariance by its actual cell length
retains the original ellipticity constant, independently of the mesh. -/
theorem eulerAveragedCovariance_elliptic (d : PlanarCoefficientField)
    (t h ε K : ℝ) (hh : 0 < h)
    (hb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i x, ‖d.covariance i (s,x)‖ ≤ K)
    (hell : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀x, ∀u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,x)*u^2+2*d.covariance 1 (s,x)*u*v+
        d.covariance 2 (s,x)*v^2) (x : ℝ × ℝ) :
    ∀u v : ℝ, ε*(u^2+v^2) ≤ d.eulerAveragedCovariance t h 0 x*u^2+
      2*d.eulerAveragedCovariance t h 1 x*u*v+d.eulerAveragedCovariance t h 2 x*v^2 := by
  have hi (i : Fin 3) := planarCellIntegral_slice_integrable (d.covariance i)
    (d.covariance_measurable i) t h K (hb.mono (fun s hs => hs i)) x
  have he := planarCellIntegral_elliptic (d.covariance 0) (d.covariance 1)
    (d.covariance 2) t h ε hh.le x (hi 0) (hi 1) (hi 2) (hell.mono (fun s hs => hs x))
  intro u v
  have hdiv := (div_le_div_of_nonneg_right (he u v) hh.le)
  have hlhs : h*ε*(u^2+v^2)/h = ε*(u^2+v^2) := by field_simp
  rw [hlhs] at hdiv
  exact hdiv.trans_eq (by unfold eulerAveragedCovariance; ring)

/-- The normalized profile uses precisely the cell-averaged drift and
the Cholesky factor of the cell-averaged covariance of the original Euler
step. It requires no time-continuity hypothesis. -/
theorem eulerStep_adjointProfile_eq_cell_averages (d : PlanarCoefficientField)
    (t h : ℝ) (hh : 0 < h) (ρ : ℝ × ℝ → ℝ) :
    (d.eulerStep t h).adjointParabolicProfile ρ (Real.sqrt h) =
      planarParabolicAdjointProfile ρ (d.eulerAveragedDrift t h 0)
        (d.eulerAveragedDrift t h 1)
        (fun x => planarCholesky (d.eulerAveragedCovariance t h 0 x)
          (d.eulerAveragedCovariance t h 1 x) (d.eulerAveragedCovariance t h 2 x) 0)
        (fun x => planarCholesky (d.eulerAveragedCovariance t h 0 x)
          (d.eulerAveragedCovariance t h 1 x) (d.eulerAveragedCovariance t h 2 x) 1)
        (fun x => planarCholesky (d.eulerAveragedCovariance t h 0 x)
          (d.eulerAveragedCovariance t h 1 x) (d.eulerAveragedCovariance t h 2 x) 2)
        (Real.sqrt h) := by
  unfold PlanarGaussianStep.adjointParabolicProfile
  simp only [eulerStep, add_sub_cancel_left, Real.sq_sqrt hh.le]
  simp only [planarCholesky_normalized _ _ _ h hh]
  rfl

end PlanarCoefficientField
end
end LSV
