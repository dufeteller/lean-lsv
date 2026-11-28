import LSV.Classical.WholeSpaceGaussianEulerProfileParameters
import LSV.PlanarCholeskyC3Bounds
import LSV.GaussianProfileEnvelopeCalculus
import LSV.Classical.WholeSpaceGaussianCutoffC3

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The ellipticity needed to differentiate the normalized Cholesky
parameters belongs to the actual averaged covariance at every cell. -/
theorem normalizedEulerGaussianCovariance_elliptic
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) (t h : ℝ) (hh : 0 < h) :
    let F := C.localizedGaussianField H ε (4*n+3)
    ∀x : ℝ × ℝ, ∀u v : ℝ,
      ε*(u^2+v^2) ≤ F.eulerAveragedCovariance t h 0 x*u^2+
        2*F.eulerAveragedCovariance t h 1 x*u*v+F.eulerAveragedCovariance t h 2 x*v^2 := by
  obtain ⟨K,hK,L,hb⟩ := C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε (4*n+3)
  intro x
  apply (C.localizedGaussianField H ε (4*n+3)).eulerAveragedCovariance_elliptic t h ε K hh
  · exact ae_restrict_of_ae (hb.mono (fun s hs i => (hs.2 i).1))
  · exact ae_restrict_of_ae (C.localizedGaussianCovariance_elliptic H ε hε (4*n+3))

/-- The normalized mean parameters include sqrt(h), whose contribution
is uniformly bounded by sqrt(T). The density is not involved in this estimate. -/
theorem normalizedEulerGaussianMeans_uniform_C3
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃B : ℝ, 0 ≤ B ∧ ∀t h : ℝ, 0 < h → h ≤ d.T → ∀i : Fin 2,
      ContDiff ℝ 3 (fun x => Real.sqrt h *
        (C.localizedGaussianField H ε (4*n+3)).eulerAveragedDrift t h i x) ∧
      ∀k : ℕ, k ≤ 3 → ∀x,
        ‖iteratedFDeriv ℝ k (fun y => Real.sqrt h *
          (C.localizedGaussianField H ε (4*n+3)).eulerAveragedDrift t h i y) x‖ ≤ B := by
  obtain ⟨K,hK,hb⟩ := C.localizedGaussianEuler_averaged_iteratedFDeriv_uniform H hlampos hi₀ ε hε (4*n+3)
  refine ⟨Real.sqrt d.T*K,by positivity,?_⟩
  intro t h hh hhT i
  have hc := (hb t h hh).1 i
  refine ⟨contDiff_const.mul hc.1,?_⟩
  intro k hk x
  have hs := scalar_C3_const_mul_budget (Real.sqrt h) _ hc.1 K hc.2 k hk x
  rw [abs_of_nonneg (Real.sqrt_nonneg h)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhT) hK)


/-- One uniform genuine C3 certificate for all five actual normalized
parameters. The same statement retains the strict pivot lower bounds. -/
theorem normalizedEulerGaussianParameter_profile_budget
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃B : ℝ, 0 ≤ B ∧ ∀t h : ℝ, 0 < h → h ≤ d.T →
      (∀i : Fin 5, GaussianProfileC3Bound (C.normalizedEulerGaussianParameter H ε n t h i) B) ∧
      ∀x : ℝ × ℝ,
        Real.sqrt ε ≤ C.normalizedEulerGaussianParameter H ε n t h 2 x ∧
        Real.sqrt ε ≤ C.normalizedEulerGaussianParameter H ε n t h 4 x := by
  obtain ⟨M,hM,hm⟩ := C.normalizedEulerGaussianMeans_uniform_C3 H hlampos hi₀ ε hε n
  obtain ⟨K,hK,hk⟩ := C.localizedGaussianEuler_averaged_iteratedFDeriv_uniform H hlampos hi₀ ε hε (4*n+3)
  obtain ⟨L,hL,hc⟩ := planarCholesky_uniform_C3_bound (X := ℝ × ℝ) ε K hε hK
  refine ⟨M+L,by positivity,?_⟩
  intro t h hh hhT
  let F := C.localizedGaussianField H ε (4*n+3)
  let A := F.eulerAveragedCovariance t h
  have ha (i : Fin 3) := (hk t h hh).2 i
  have hchol := hc (A 0) (A 1) (A 2) (ha 0).1 (ha 1).1 (ha 2).1
    (ha 0).2 (ha 1).2 (ha 2).2 (C.normalizedEulerGaussianCovariance_elliptic H hlampos hi₀ ε hε n t h hh)
  have hpm (i : Fin 2) : GaussianProfileC3Bound
      (fun x => Real.sqrt h*F.eulerAveragedDrift t h i x) (M+L) := by
    have hmi := hm t h hh hhT i
    exact (show GaussianProfileC3Bound _ M from
      ⟨hmi.1,fun x k hkn => hmi.2 k hkn x⟩).mono (le_add_of_nonneg_right hL)
  have hpc (i : Fin 3) : GaussianProfileC3Bound
      (fun x => planarCholesky (A 0 x) (A 1 x) (A 2 x) i) (M+L) := by
    exact (show GaussianProfileC3Bound _ L from
      ⟨(hchol i).1,fun x k hkn => (hchol i).2 k hkn x⟩).mono (le_add_of_nonneg_left hM)
  constructor
  · intro i
    fin_cases i
    · exact hpm 0
    · exact hpm 1
    · exact hpc 0
    · exact hpc 1
    · exact hpc 2
  · exact C.normalizedEulerGaussianParameter_pivots H hlampos hi₀ ε hε n t h hh

/-- Equivalent explicit derivative norms, uniform in every cell start,
positive cell length at most T, and source position. -/
theorem normalizedEulerGaussianParameter_uniform_C3
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃B : ℝ, 0 ≤ B ∧ ∀t h : ℝ, 0 < h → h ≤ d.T → ∀i : Fin 5,
      ContDiff ℝ 3 (C.normalizedEulerGaussianParameter H ε n t h i) ∧
      ∀k : ℕ, k ≤ 3 → ∀x,
        ‖iteratedFDeriv ℝ k (C.normalizedEulerGaussianParameter H ε n t h i) x‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := C.normalizedEulerGaussianParameter_profile_budget H hlampos hi₀ ε hε n
  exact ⟨B,hB,fun t h hh hhT i =>
    ⟨((hb t h hh hhT).1 i).smooth,fun k hkn x => ((hb t h hh hhT).1 i).bound x k hkn⟩⟩

/-- The same frozen-time source is a compactly supported C3 function
of the source position. This is qualitative integrability for each z,
not the uniform double-integral envelope needed by the strong remainder. -/
theorem normalizedEulerGaussianSource_C3_compact
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) (t h : ℝ) (ht : 0 ≤ t) (hh : 0 < h)
    (hhT : h ≤ d.T) (z : ℝ × ℝ) :
    ContDiff ℝ 3 (fun x => C.normalizedEulerGaussianSource H ε n t h x z) ∧
      HasCompactSupport (fun x => C.normalizedEulerGaussianSource H ε n t h x z) ∧
      ∀k : ℕ, k ≤ 3 → Integrable
        (iteratedFDeriv ℝ k (fun x => C.normalizedEulerGaussianSource H ε n t h x z)) volume := by
  obtain ⟨B,hB,hb⟩ := C.normalizedEulerGaussianParameter_profile_budget H hlampos hi₀ ε hε n
  have hp := (hb t h hh hhT).1
  have hpiv := (hb t h hh hhT).2
  have h2 (x) : C.normalizedEulerGaussianParameter H ε n t h 2 x ≠ 0 :=
    ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (hpiv x).1)
  have h4 (x) : C.normalizedEulerGaussianParameter H ε n t h 4 x ≠ 0 :=
    ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (hpiv x).2)
  have hc : ContDiff ℝ 3 (fun x => C.normalizedEulerGaussianSource H ε n t h x z) :=
    planarAdjointGaussianSource_contDiff _ _ _ _ _ _
      (C.timeGaussianCutoffDensity_contDiff_three ε hε n t ht)
      (hp 0).smooth (hp 1).smooth (hp 2).smooth (hp 3).smooth (hp 4).smooth h2 h4 z
  have hs : HasCompactSupport (fun x => C.normalizedEulerGaussianSource H ε n t h x z) :=
    planarAdjointGaussianSource_hasCompactSupport _ _ _ _ _ _
      (C.timeGaussianCutoffDensity_compact ε n t) z
  exact ⟨hc,hs,fun k hk => (hc.continuous_iteratedFDeriv (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hs.iteratedFDeriv k)⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
