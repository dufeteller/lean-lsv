import LSV.PlanarGaussianProfileUniformEnvelope
import LSV.PlanarPolynomialGaussianIntegrable

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Multiplication by the actual source weight preserves the common
polynomial-Gaussian envelope of the true derivatives through order three.
The constants are selected before the source or the parameter fields. -/
theorem planarAdjointGaussianSource_uniform_derivative_envelope
    (δ M K R : ℝ) (hδ : 0<δ) (hM : 0≤M) (hK : 0≤K) (hR : 0≤R) :
    ∃B γ : ℝ, 0<B ∧ 0<γ ∧
      Integrable (fun z : ℝ × ℝ => B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)) volume ∧
      Integrable (fun z : ℝ × ℝ => ‖z‖^3*(B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2))) volume ∧
      ∀ρ mx my a b c : (ℝ × ℝ) → ℝ,
      GaussianProfileC3Bound ρ R →
      GaussianProfileC3Bound mx K → GaussianProfileC3Bound my K →
      GaussianProfileC3Bound a K → GaussianProfileC3Bound b K →
      GaussianProfileC3Bound c K →
      (∀x, δ≤a x ∧ δ≤c x) →
      (∀x, |mx x|≤M ∧ |my x|≤M ∧ |a x|≤M ∧ |b x|≤M ∧ |c x|≤M) →
      ∀z x : ℝ × ℝ, ∀n : ℕ, n≤3 →
      ‖iteratedFDeriv ℝ n
        (fun y => planarAdjointGaussianSource ρ mx my a b c y z) x‖ ≤
        B*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2) := by
  obtain ⟨C,γ,hC,hγ,hbound⟩ :=
    planarTriangularGaussianDensity_uniform_derivative_envelope δ M K hδ hM hK
  refine ⟨1+8*R*C,γ,by positivity,hγ,
    planar_polynomial_gaussian_const_integrable _ 6 γ hγ,
    planar_polynomial_gaussian_cubic_integrable _ 6 γ hγ,?_⟩
  intro ρ mx my a b c hρ hmx hmy ha hb hc hlow hvalues z x n hn
  have hkernel : GaussianProfileC3Bound
      (fun y => planarTriangularGaussianDensity (mx y) (my y) (a y) (b y) (c y) z)
      (C*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)) := by
    refine ⟨?_,?_⟩
    · exact planarTriangularGaussianDensity_contDiff_parameters mx my a b c
        (fun _ => z.1) (fun _ => z.2) hmx.smooth hmy.smooth ha.smooth hb.smooth hc.smooth
        contDiff_const contDiff_const
        (fun y => ne_of_gt (hδ.trans_le (hlow y).1))
        (fun y => ne_of_gt (hδ.trans_le (hlow y).2))
    · intro y k hk
      exact hbound mx my a b c hmx hmy ha hb hc hlow hvalues z y k hk
  have hh := (hρ.mul hkernel).bound x n hn
  change ‖iteratedFDeriv ℝ n (fun y => ρ y *
    planarTriangularGaussianDensity (mx y) (my y) (a y) (b y) (c y) z) x‖ ≤ _
  calc
    _ ≤ 8*R*(C*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2)) := hh
    _ = (8*R*C)*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2) := by ring
    _ ≤ (1+8*R*C)*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2) := by
      gcongr
      linarith

end
end LSV
