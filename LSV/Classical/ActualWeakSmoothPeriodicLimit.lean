import LSV.ActualWeakSmoothPeriodicLimit
import LSV.Classical.FourierFilterWeakIdentity

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Full smooth PERIODIC spatial test equation of the constructed strong
limit, including its true initial density. C2 Fourier approximations, finite
Fourier identities, all integrability and the same nonlinear fluxes are derived.
This still does not assert a narrowly continuous probability curve or the
original whole-space stochastic theorem. -/
theorem actual_weak_identity_smooth_periodic (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hp : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T=0) :
    (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φ (w.1.2,w.2)*g.limitAssociatedDensity L.density w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    (∫ w, g.limitGeneratorKernel L.density β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ = 0 := by
  have ha n := smooth_periodic_test_fourier_jet_approximation g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy φ hφ hp (diagonalPenalty n) (diagonalPenalty_positive n)
  choose a hApprox using ha
  let φn : ℕ → ℝ × ℝ → ℝ := fun n => fourierSpatialFilter g.initial.Lx g.initial.Ly (a n) φ
  have hφn n : ContDiff ℝ ∞ (φn n) := fourierSpatialFilter_smooth _ _ (a n) φ hφ.continuous
  apply S.actual_weak_identity_test_closure hg L β β' hβ.continuous hβ' φ hφ φn hφn
    diagonalPenalty (fun n => (diagonalPenalty_positive n).le) diagonalPenalty_tendsto
  · intro n z _
    have hh := (hApprox n (0 : Fin 6) z).le
    simpa only [spatialTestJet,Matrix.cons_val_zero] using hh
  · intro n i z _
    exact generator_weight_error_of_test_jet_error (φn n) φ (diagonalPenalty n)
      (diagonalPenalty_positive n).le z (fun j => (hApprox n j z).le) i
  · intro n
    exact S.fourierSpatialFilter_weak_identity hg L β β' K hβ hβ' hderiv hterminal (a n) φ hφ.continuous
end ClassicalSelectedFiniteDensitySequence
end
end LSV
