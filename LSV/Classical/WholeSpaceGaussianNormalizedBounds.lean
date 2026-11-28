import LSV.PlanarEulerNormalizedBounds
import LSV.Classical.WholeSpaceGaussianLocalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- A single compact parameter budget for every actual normalized Euler
cell. All bounds come from the original G0 data; they are uniform in the
cell location, length and source position at fixed ε and localization. -/
theorem localizedGaussianEuler_normalized_parameters_uniform
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃K : ℝ, 0 ≤ K ∧ ∀t h : ℝ, 0 < h → ∀x : ℝ × ℝ,
      let F := C.localizedGaussianField H ε m
      let L := planarCholesky (F.eulerAveragedCovariance t h 0 x)
        (F.eulerAveragedCovariance t h 1 x) (F.eulerAveragedCovariance t h 2 x)
      (∀i : Fin 2, ‖F.eulerAveragedDrift t h i x‖ ≤ K) ∧
      (∀i : Fin 3, ‖F.eulerAveragedCovariance t h i x‖ ≤ K) ∧
      Real.sqrt ε ≤ L 0 ∧ L 0 ≤ Real.sqrt K ∧ ‖L 1‖ ≤ K / Real.sqrt ε ∧
        Real.sqrt ε ≤ L 2 ∧ L 2 ≤ Real.sqrt K := by
  obtain ⟨K, hK, L, hb⟩ := C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  refine ⟨K, hK, ?_⟩
  intro t h hh x
  have hdb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i z,
      ‖(C.localizedGaussianField H ε m).drift i (s,z)‖ ≤ K :=
    ae_restrict_of_ae (hb.mono (fun s hs i => (hs.1 i).1))
  have hcb : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀i z,
      ‖(C.localizedGaussianField H ε m).covariance i (s,z)‖ ≤ K :=
    ae_restrict_of_ae (hb.mono (fun s hs i => (hs.2 i).1))
  have he : ∀ᵐs ∂volume.restrict (Ioc t (t+h)), ∀z, ∀u v : ℝ,
      ε*(u^2+v^2) ≤ (C.localizedGaussianField H ε m).covariance 0 (s,z)*u^2+
        2*(C.localizedGaussianField H ε m).covariance 1 (s,z)*u*v+
        (C.localizedGaussianField H ε m).covariance 2 (s,z)*v^2 :=
    ae_restrict_of_ae (C.localizedGaussianCovariance_elliptic H ε hε m)
  exact ⟨fun i => (C.localizedGaussianField H ε m).eulerAveragedDrift_bound t h K hh hdb i x,
    fun i => (C.localizedGaussianField H ε m).eulerAveragedCovariance_bound t h K hh hcb i x,
    (C.localizedGaussianField H ε m).eulerAveragedCovariance_parameter_bounds
      t h ε K hh hε hK hcb he x⟩

/-- The actual normalized mean parameters are uniformly bounded over
the grid cell lengths h≤T, with the dependence on T made explicit. -/
theorem localizedGaussianEuler_normalized_means_uniform
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃K : ℝ, 0 ≤ K ∧ ∀t h : ℝ, 0 < h → h ≤ d.T → ∀i : Fin 2, ∀x : ℝ × ℝ,
      ‖Real.sqrt h * (C.localizedGaussianField H ε m).eulerAveragedDrift t h i x‖ ≤
        Real.sqrt d.T * K := by
  obtain ⟨K, hK, L, hb⟩ := C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  refine ⟨K, hK, ?_⟩
  intro t h hh hhT i x
  exact (C.localizedGaussianField H ε m).eulerAveragedDrift_gaussian_mean_bound
    t h d.T K hh hhT hK
    (ae_restrict_of_ae (hb.mono (fun s hs i => (hs.1 i).1))) i x

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
