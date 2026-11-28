import LSV.Classical.WholeSpaceGaussianEulerProfileC3
import LSV.Classical.WholeSpaceGaussianCutoffC3Uniform
import LSV.PlanarAdjointGaussianEnvelope

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- An integrable Gaussian envelope for every genuine source derivative
through order three of the actual normalized Euler profile. It is uniform
in the frozen time, cell length and spatial source point. Only the original
G0 assumptions and their initial factor Gaussian moment are used. -/
theorem normalizedEulerGaussianSource_uniform_derivative_envelope
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃B γ : ℝ, 0<B ∧ 0<γ ∧
      Integrable (fun z : ℝ × ℝ => B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)) volume ∧
      Integrable (fun z : ℝ × ℝ => ‖z‖^3*(B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2))) volume ∧
      ∀t∈Icc (0:ℝ) d.T,∀h : ℝ,0<h→h≤d.T→∀z x : ℝ × ℝ,∀k : ℕ,k≤3→
      ‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖ ≤
        B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2) := by
  obtain ⟨K,hK,hparameters⟩ := C.normalizedEulerGaussianParameter_profile_budget H hlampos hi₀ ε hε n
  obtain ⟨R,hR,hsource⟩ := C.timeGaussianCutoffDensity_uniform_iteratedFDeriv_bound ε hε n
  obtain ⟨B,γ,hB,hγ,hI,hI3,hbound⟩ :=
    planarAdjointGaussianSource_uniform_derivative_envelope (Real.sqrt ε) K K R
      (Real.sqrt_pos.mpr hε) hK hK hR
  refine ⟨B,γ,hB,hγ,hI,hI3,?_⟩
  intro t ht h hh hhT z x k hk
  let P := C.normalizedEulerGaussianParameter H ε n t h
  have hp := (hparameters t h hh hhT).1
  have hρ : GaussianProfileC3Bound (C.timeGaussianCutoffDensity ε n t) R :=
    ⟨C.timeGaussianCutoffDensity_contDiff_three ε hε n t ht.1,
      fun y j hj => hsource t ht j hj y⟩
  have hvalues (y : ℝ × ℝ) (i : Fin 5) : |P i y|≤K := by
    have hi := (hp i).bound y 0 (by norm_num)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hi
  exact hbound (C.timeGaussianCutoffDensity ε n t) (P 0) (P 1) (P 2) (P 3) (P 4)
    hρ (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hparameters t h hh hhT).2
    (fun y => ⟨hvalues y 0,hvalues y 1,hvalues y 2,hvalues y 3,hvalues y 4⟩) z x k hk

/-- All these actual profile derivatives have the same compact spatial
support, even when the Gaussian parameters vary with the source point. -/
theorem normalizedEulerGaussianSource_derivative_tsupport
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (n : ℕ) (t h : ℝ) (z : ℝ × ℝ) (k : ℕ) :
    tsupport (iteratedFDeriv ℝ k (fun x => C.normalizedEulerGaussianSource H ε n t h x z)) ⊆
      Metric.closedBall 0 (4*((n:ℝ)+1)) := by
  apply (tsupport_iteratedFDeriv_subset k).trans
  exact tsupport_mul_subset_left.trans
    (tsupport_mul_subset_left.trans (spatialAdjointBufferCutoff_tsupport n))

/-- The preceding envelope also controls each spatial L1 derivative.
The fixed support factor is independent of the time and the Euler cell. -/
theorem normalizedEulerGaussianSource_uniform_spatial_L1_envelope
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃B γ : ℝ, 0≤B ∧ 0<γ ∧
      Integrable (fun z : ℝ × ℝ => B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)) volume ∧
      Integrable (fun z : ℝ × ℝ => ‖z‖^3*(B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2))) volume ∧
      ∀t∈Icc (0:ℝ) d.T,∀h : ℝ,0<h→h≤d.T→∀z : ℝ × ℝ,∀k : ℕ,k≤3→
      Integrable (iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z)) volume ∧
      (∫x,‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖) ≤
        B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2) := by
  obtain ⟨B,γ,hB,hγ,hI,hI3,hbound⟩ :=
    C.normalizedEulerGaussianSource_uniform_derivative_envelope H hlampos hi₀ ε hε n
  let S := Metric.closedBall (0 : ℝ × ℝ) (4*((n:ℝ)+1))
  have hS : IsCompact S := isCompact_closedBall _ _
  let V := (volume S).toReal
  letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (ne_of_lt hS.measure_lt_top)
  refine ⟨B*V,γ,by positivity,hγ,
    planar_polynomial_gaussian_const_integrable _ 6 γ hγ,
    planar_polynomial_gaussian_cubic_integrable _ 6 γ hγ,?_⟩
  intro t ht h hh hhT z k hk
  have hi := (C.normalizedEulerGaussianSource_C3_compact H hlampos hi₀ ε hε n t h ht.1 hh hhT z).2.2 k hk
  refine ⟨hi,?_⟩
  have he : (∫x in S,‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖)=
      ∫x,‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx
      (C.normalizedEulerGaussianSource_derivative_tsupport H ε n t h z k hh)),norm_zero]
  have hb := integral_mono hi.norm.integrableOn
    (show Integrable (fun _ : ℝ × ℝ => B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)) (volume.restrict S)
      from integrable_const _) (fun x => hbound t ht h hh hhT z x k hk)
  rw [he,integral_const] at hb
  convert hb using 1
  simp only [Measure.restrict_apply_univ,Measure.real,smul_eq_mul]
  dsimp [V]
  ring

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
