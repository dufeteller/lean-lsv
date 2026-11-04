import LSV.FourierFilterWeakIdentity

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform control of the genuine six test fields controls exactly the four
spatial generator weights, with no loss in the error constant. -/
theorem generator_weight_error_of_test_jet_error (F G : ℝ × ℝ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (z : ℝ × ℝ) (he : ∀ i : Fin 6, |spatialTestJet F i z-spatialTestJet G i z| ≤ ε)
    (i : Fin 4) :
    |generatorTestWeights (fun _ => 1) F i (0,z)-
      generatorTestWeights (fun _ => 1) G i (0,z)| ≤ ε := by
  have hx : |partialX F z-partialX G z| ≤ ε := by simpa [spatialTestJet] using he 1
  have hy : |partialY F z-partialY G z| ≤ ε := by simpa [spatialTestJet] using he 2
  have hxx : |partialX (partialX F) z-partialX (partialX G) z| ≤ ε := by
    simpa [spatialTestJet] using he 3
  have hxy : |partialY (partialX F) z-partialY (partialX G) z| ≤ ε := by
    simpa [spatialTestJet] using he 4
  have hyy : |partialY (partialY F) z-partialY (partialY G) z| ≤ ε := by
    simpa [spatialTestJet] using he 5
  fin_cases i
  · have hprice : |(partialX (partialX F) z-partialX F z)/2-
        (partialX (partialX G) z-partialX G z)/2| ≤ ε := by
      have hid : (partialX (partialX F) z-partialX F z)/2-
          (partialX (partialX G) z-partialX G z)/2 =
          ((partialX (partialX F) z-partialX (partialX G) z)-(partialX F z-partialX G z))/2 := by ring
      rw [hid,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have ht := abs_sub_le (partialX (partialX F) z-partialX (partialX G) z) 0
        (partialX F z-partialX G z)
      simp only [sub_zero,zero_sub,abs_neg] at ht
      linarith
    simpa [generatorTestWeights] using hprice
  · simpa [generatorTestWeights] using hxy
  · have hid : |partialY (partialY F) z/2-partialY (partialY G) z/2| ≤ ε := by
      rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    simpa [generatorTestWeights] using hid
  · simpa [generatorTestWeights] using hy

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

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
end SelectedFiniteDensitySequence
end
end LSV
