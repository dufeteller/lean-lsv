import LSV.Classical.WholeSpaceGaussianEulerProfileEnvelope
import LSV.PlanarPartialDerivativeIntegral
import Mathlib.MeasureTheory.Integral.Prod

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

/-- Joint regularity of the actual profile, not just regularity for each
fixed Gaussian innovation. This supplies measurability of its true partial
derivatives before applying the uniform integrable envelope. -/
theorem normalizedEulerGaussianSource_joint_C3
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (t h : ℝ) (ht : 0≤t) (hh : 0<h) (hhT : h≤d.T) :
    ContDiff ℝ 3 (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      C.normalizedEulerGaussianSource H ε n t h w.1 w.2) := by
  obtain ⟨B,hB,hparameters⟩ := C.normalizedEulerGaussianParameter_profile_budget H hlampos hi₀ ε hε n
  let P := C.normalizedEulerGaussianParameter H ε n t h
  have hp := (hparameters t h hh hhT).1
  have hpiv := (hparameters t h hh hhT).2
  have hkernel := planarTriangularGaussianDensity_contDiff_parameters
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => P 0 w.1)
    (fun w => P 1 w.1) (fun w => P 2 w.1) (fun w => P 3 w.1) (fun w => P 4 w.1)
    (fun w => w.2.1) (fun w => w.2.2)
    ((hp 0).smooth.comp contDiff_fst) ((hp 1).smooth.comp contDiff_fst)
    ((hp 2).smooth.comp contDiff_fst) ((hp 3).smooth.comp contDiff_fst)
    ((hp 4).smooth.comp contDiff_fst) contDiff_snd.fst contDiff_snd.snd
    (fun w => ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (hpiv w.1).1))
    (fun w => ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (hpiv w.1).2))
  exact ((C.timeGaussianCutoffDensity_contDiff_three ε hε n t ht).comp contDiff_fst).mul hkernel

/-- A common finite budget for the iterated spatial L1 derivatives and
their cubic innovation weight. The outer integrals are genuine integrals
of measurable functions; measurability is derived from joint C3. -/
theorem normalizedEulerGaussianSource_uniform_integrated_derivatives
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃Q : ℝ,0≤Q ∧ ∀t∈Icc (0:ℝ) d.T,∀h : ℝ,0<h→h≤d.T→∀k : ℕ,k≤3→
      Integrable (fun z : ℝ × ℝ =>
        ∫x,‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖) volume ∧
      Integrable (fun z : ℝ × ℝ => ‖z‖^3*
        ∫x,‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖) volume ∧
      (∫z,‖z‖^3*∫x,‖iteratedFDeriv ℝ k
        (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖)≤Q := by
  obtain ⟨B,γ,hB,hγ,hI,hI3,hbound⟩ :=
    C.normalizedEulerGaussianSource_uniform_spatial_L1_envelope H hlampos hi₀ ε hε n
  let E : (ℝ × ℝ) → ℝ := fun z => B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)
  refine ⟨∫z,‖z‖^3*E z,integral_nonneg (fun z => by dsimp [E]; positivity),?_⟩
  intro t ht h hh hhT k hk
  let L : (ℝ × ℝ) → ℝ := fun z =>
    ∫x,‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y z) x‖
  have hcont := continuous_norm_partial_iteratedFDeriv
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => C.normalizedEulerGaussianSource H ε n t h w.1 w.2)
    3 k (C.normalizedEulerGaussianSource_joint_C3 H hlampos hi₀ ε hε n t h ht.1 hh hhT) hk
  have hsm : StronglyMeasurable L := hcont.stronglyMeasurable.integral_prod_left'
  have hnonneg (z : ℝ × ℝ) : 0≤L z := integral_nonneg (fun _ => norm_nonneg _)
  have hle (z : ℝ × ℝ) : L z≤E z := (hbound t ht h hh hhT z k hk).2
  have hLi : Integrable L volume := hI.mono' hsm.aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_of_nonneg (hnonneg z)]; exact hle z))
  have hWsm : StronglyMeasurable (fun z : ℝ × ℝ => ‖z‖^3*L z) :=
    (continuous_norm.pow 3).stronglyMeasurable.mul hsm
  have hWle (z : ℝ × ℝ) : ‖z‖^3*L z≤‖z‖^3*E z :=
    mul_le_mul_of_nonneg_left (hle z) (by positivity)
  have hWi : Integrable (fun z : ℝ × ℝ => ‖z‖^3*L z) volume :=
    hI3.mono' hWsm.aestronglyMeasurable
      (ae_of_all _ (fun z => by rw [Real.norm_of_nonneg (by positivity : 0≤‖z‖^3*L z)]; exact hWle z))
  exact ⟨hLi,hWi,integral_mono hWi hI3 hWle⟩

/-- Fubini is applicable to the actual weighted partial derivatives on
the product of innovation space and source space. In particular the
double integral required by the strong Taylor estimate has one budget
chosen before every cell, without postulating joint measurability. -/
theorem normalizedEulerGaussianSource_uniform_product_derivatives
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃Q : ℝ,0≤Q ∧ ∀t∈Icc (0:ℝ) d.T,∀h : ℝ,0<h→h≤d.T→∀k : ℕ,k≤3→
      Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ‖w.1‖^3*
        ‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y w.1) w.2‖)
        (volume.prod volume) ∧
      (∫w : (ℝ × ℝ) × (ℝ × ℝ),‖w.1‖^3*
        ‖iteratedFDeriv ℝ k (fun y => C.normalizedEulerGaussianSource H ε n t h y w.1) w.2‖
        ∂volume.prod volume)≤Q := by
  obtain ⟨Q,hQ,hbudget⟩ := C.normalizedEulerGaussianSource_uniform_integrated_derivatives H hlampos hi₀ ε hε n
  refine ⟨Q,hQ,?_⟩
  intro t ht h hh hhT k hk
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w =>
    C.normalizedEulerGaussianSource H ε n t h w.1 w.2
  have hF : ContDiff ℝ 3 F :=
    C.normalizedEulerGaussianSource_joint_C3 H hlampos hi₀ ε hε n t h ht.1 hh hhT
  have hspatial (z : ℝ × ℝ) : Integrable (iteratedFDeriv ℝ k (fun x => F (x,z))) volume :=
    (C.normalizedEulerGaussianSource_C3_compact H hlampos hi₀ ε hε n t h ht.1 hh hhT z).2.2 k hk
  have hi := hbudget t ht h hh hhT k hk
  have houter : Integrable (fun z : ℝ × ℝ => ‖z‖^3*
      ∫x,‖iteratedFDeriv ℝ k (fun y => F (y,z)) x‖) volume := hi.2.1
  have hGi := partial_iteratedFDeriv_cubic_product_integrable F k hF hk hspatial houter
  refine ⟨hGi,?_⟩
  rw [partial_iteratedFDeriv_cubic_product_integral F k hF hk hspatial houter]
  exact hi.2.2

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
