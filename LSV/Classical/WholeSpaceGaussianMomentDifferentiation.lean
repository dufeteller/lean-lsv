import LSV.PlanarAdjointMomentDifferentiation
import LSV.Classical.WholeSpaceGaussianEulerProfileIntegrable

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

theorem planarAdjointMomentMonomial_bound (i : Fin 6) (z : ℝ × ℝ) :
    |planarAdjointMomentMonomial i z| ≤ (1+‖z‖)^2 := by
  have hx : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have hy : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  have h0 := norm_nonneg z
  have hq : ‖z‖^2 ≤ (1+‖z‖)^2 := by nlinarith
  fin_cases i
  · change |(1:ℝ)| ≤ _
    rw [abs_one]
    nlinarith
  · change |z.1| ≤ _
    exact hx.trans (by nlinarith)
  · change |z.2| ≤ _
    exact hy.trans (by nlinarith)
  · change |z.1^2| ≤ _
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans hq
  · change |z.1*z.2| ≤ _
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) h0).trans (by simpa [pow_two] using hq)
  · change |z.2^2| ≤ _
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hy 2).trans hq

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Both directional derivatives of each of the six actual Euler moments
pass under the integral, with an integrable weighted Gaussian majorant. -/
theorem normalizedEulerGaussianMoment_directional_derivatives
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (t h : ℝ) (ht : t∈Icc 0 d.T) (hh : 0<h)
    (hhT : h≤d.T) (i : Fin 6) (v u x : ℝ × ℝ) :
    let F := C.normalizedEulerGaussianSource H ε n t h
    let w := planarAdjointMomentMonomial i
    let m := fun y => ∫z, w z * F y z
    let D := fun z => spatialDirectionalPartial v (fun y => F y z)
    Integrable (fun z => w z * D z x) volume ∧
    Integrable (fun z => w z * spatialDirectionalPartial u (D z) x) volume ∧
    spatialDirectionalPartial v m x = (∫z, w z * D z x) ∧
    spatialDirectionalPartial u (spatialDirectionalPartial v m) x =
      (∫z, w z * spatialDirectionalPartial u (D z) x) := by
  obtain ⟨B,γ,hB,hγ,_,_,henv⟩ :=
    C.normalizedEulerGaussianSource_uniform_derivative_envelope H hlampos hi₀ ε hε n
  let F := C.normalizedEulerGaussianSource H ε n t h
  let E : (ℝ × ℝ) → ℝ := fun z => B*(1+‖z‖)^8*Real.exp (-γ*‖z‖^2)
  have hw : Measurable (planarAdjointMomentMonomial i) := by
    fin_cases i
    · exact measurable_const
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_fst.pow_const 2
    · exact measurable_fst.mul measurable_snd
    · exact measurable_snd.pow_const 2
  have henv' (k : ℕ) (hk : k≤2) (y z : ℝ × ℝ) :
      |planarAdjointMomentMonomial i z| * ‖iteratedFDeriv ℝ k (fun a => F a z) y‖ ≤ E z := by
    calc
      _ ≤ (1+‖z‖)^2*(B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)) :=
        mul_le_mul (planarAdjointMomentMonomial_bound i z)
          (henv t ht h hh hhT z y k (hk.trans (by decide))) (norm_nonneg _) (by positivity)
      _ = E z := by dsimp [E]; ring
  exact planar_weighted_profile_directional_derivatives
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2)
    (C.normalizedEulerGaussianSource_joint_C3 H hlampos hi₀ ε hε n t h ht.1 hh hhT)
    _ E hw (planar_polynomial_gaussian_const_integrable B 8 γ hγ) henv' v u x

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
