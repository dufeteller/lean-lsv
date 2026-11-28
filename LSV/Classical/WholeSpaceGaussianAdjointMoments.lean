import LSV.PlanarAdjointMomentExpansion
import LSV.Classical.WholeSpaceGaussianEulerProfileC3

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Exact raw moments of the same normalized profile used by the Euler adjoint. -/
theorem normalizedEulerGaussianSource_raw_moments
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (t h : ℝ) (hh : 0<h)
    (i : Fin 6) (x : ℝ × ℝ) :
    let F := C.localizedGaussianField H ε (4*n+3)
    let G := C.normalizedEulerGaussianSource H ε n t h
    Integrable (fun z => G x z * planarAdjointMomentMonomial i z) volume ∧
    (∫z, G x z * planarAdjointMomentMonomial i z) =
      planarNormalizedAdjointMoments h (F.eulerAveragedDrift t h) (F.eulerAveragedCovariance t h)
        (C.timeGaussianCutoffDensity ε n t) i x := by
  let F := C.localizedGaussianField H ε (4*n+3)
  let a := F.eulerAveragedCovariance t h
  let L := fun i y => planarCholesky (a 0 y) (a 1 y) (a 2 y) i
  have hell := C.normalizedEulerGaussianCovariance_elliptic H hlampos hi₀ ε hε n t h hh
  apply planar_normalized_profile_moments h hh.le (F.eulerAveragedDrift t h) a L
  intro y
  obtain ⟨hA,hE⟩ := planar_elliptic_pivots (a 0 y) (a 1 y) (a 2 y) ε hε (hell y)
  have hp := C.normalizedEulerGaussianParameter_pivots H hlampos hi₀ ε hε n t h hh y
  exact ⟨ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le hp.1),
    ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le hp.2),
    planarCholesky_covariance _ _ _ (hε.trans_le hA) (hε.le.trans hE)⟩

/-- Identification of the Taylor polynomial formed from the moment
functions of the actual profile. -/
theorem normalizedEulerGaussianMomentTaylor_eq_adjoint
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (t h : ℝ) (ht : 0≤t) (hh : 0<h)
    (x : ℝ × ℝ) :
    let F := C.localizedGaussianField H ε (4*n+3)
    let b := F.eulerAveragedDrift t h
    let a := F.eulerAveragedCovariance t h
    let p := C.timeGaussianCutoffDensity ε n t
    planarAdjointMomentTaylor h (fun i y =>
      ∫z, C.normalizedEulerGaussianSource H ε n t h y z * planarAdjointMomentMonomial i z) x =
      p x+h*spatialAdjointDensity b a p x+
        h^2*spatialAdjointDensity (fun _ _ => 0) (planarDriftSquareCovariance b) p x := by
  obtain ⟨K,hK,hc⟩ := C.localizedGaussianEuler_averaged_uniform_C3 H hlampos hi₀ ε hε (4*n+3)
  have he : (fun i y => ∫z,
      C.normalizedEulerGaussianSource H ε n t h y z * planarAdjointMomentMonomial i z) =
      planarNormalizedAdjointMoments h
        ((C.localizedGaussianField H ε (4*n+3)).eulerAveragedDrift t h)
        ((C.localizedGaussianField H ε (4*n+3)).eulerAveragedCovariance t h)
        (C.timeGaussianCutoffDensity ε n t) :=
    funext (fun i => funext (fun y =>
      (C.normalizedEulerGaussianSource_raw_moments H hlampos hi₀ ε hε n t h hh i y).2))
  dsimp only
  rw [he]
  exact planar_normalized_moment_adjoint_identity h hh.le _ _ _
    (fun i => ((hc t h hh).1 i).1.of_le (by norm_num))
    (fun i => ((hc t h hh).2 i).1.of_le (by norm_num))
    (C.timeGaussianCutoffDensity_contDiff_two ε hε n t ht) x

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
