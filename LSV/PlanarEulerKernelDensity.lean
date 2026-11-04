import LSV.PlanarGaussianKernelDensity
import LSV.PlanarEulerCharacteristics

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- Both actual Cholesky pivots of a positive-time Euler step are
strictly positive, as a consequence of cell-integrated ellipticity. -/
theorem eulerStep_diagonal_positive (d : PlanarCoefficientField)
    (t h ε : ℝ) (hh : 0 < h) (hε : 0 < ε) (z : ℝ × ℝ)
    (hi : ∀i, IntegrableOn (fun s => d.covariance i (s,z)) (Ioc t (t+h)))
    (hell : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,z)*u^2 + 2*d.covariance 1 (s,z)*u*v +
        d.covariance 2 (s,z)*v^2) :
    0 < (d.eulerStep t h).lowerXX z ∧ 0 < (d.eulerStep t h).lowerYY z := by
  have hc := planarCellIntegral_elliptic _ _ _ t h ε hh.le z (hi 0) (hi 1) (hi 2) hell
  have hp := planar_elliptic_pivots _ _ _ (h*ε) (mul_pos hh hε) hc
  exact ⟨Real.sqrt_pos.mpr ((mul_pos hh hε).trans_le hp.1),
    Real.sqrt_pos.mpr ((mul_pos hh hε).trans_le hp.2)⟩

/-- The actual Euler transition has the explicit triangular Lebesgue
density; no nondegeneracy premise is added to the coefficient assumptions. -/
theorem eulerStep_kernel_eq_withDensity (d : PlanarCoefficientField)
    (t h ε : ℝ) (hh : 0 < h) (hε : 0 < ε) (z : ℝ × ℝ)
    (hi : ∀i, IntegrableOn (fun s => d.covariance i (s,z)) (Ioc t (t+h)))
    (hell : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,z)*u^2 + 2*d.covariance 1 (s,z)*u*v +
        d.covariance 2 (s,z)*v^2) :
    (d.eulerStep t h).kernel z =
      volume.withDensity (fun y => ENNReal.ofReal ((d.eulerStep t h).density z y)) := by
  have hp := d.eulerStep_diagonal_positive t h ε hh hε z hi hell
  exact (d.eulerStep t h).kernel_eq_withDensity z hp.1.ne' hp.2.ne'

/-- In the bounded localized branch, the slice integrability used above
is itself derived from the common almost-everywhere coefficient bound. -/
theorem eulerStep_kernel_density_of_bound (d : PlanarCoefficientField)
    (t h ε K : ℝ) (hh : 0 < h) (hε : 0 < ε)
    (hb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i z, ‖d.covariance i (s,z)‖ ≤ K)
    (hell : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀z, ∀u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,z)*u^2 + 2*d.covariance 1 (s,z)*u*v +
        d.covariance 2 (s,z)*v^2) (z : ℝ × ℝ) :
    (d.eulerStep t h).kernel z =
        volume.withDensity (fun y => ENNReal.ofReal ((d.eulerStep t h).density z y)) ∧
      (∀y, 0 < (d.eulerStep t h).density z y) := by
  have hi (i : Fin 3) := planarCellIntegral_slice_integrable _
    (d.covariance_measurable i) t h K (hb.mono (fun s hs => hs i)) z
  have he := hell.mono (fun s hs => hs z)
  have hp := d.eulerStep_diagonal_positive t h ε hh hε z hi he
  exact ⟨d.eulerStep_kernel_eq_withDensity t h ε hh hε z hi he,
    (d.eulerStep t h).density_pos z hp.1.ne' hp.2.ne'⟩

end PlanarCoefficientField
end
end LSV
