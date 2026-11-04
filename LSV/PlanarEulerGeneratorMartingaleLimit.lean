import LSV.PlanarEulerGeneratorVanishing
import LSV.PlanarPathGeneratorEquation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- Every smooth compact generator test is a true martingale under the
same subsequential Euler path limit. The residual is derived from the
actual Gaussian transitions; it is not an additional hypothesis. -/
theorem euler_limit_generator_martingales
    (d : PlanarCoefficientField) (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T)
    (L₀ : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L₀ (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L₀ (fun z=>d.covariance i (s,z)))
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hp : Tendsto (fun n=>d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀)
      atTop (𝓝 P))
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    Martingale (d.pathGeneratorCompensated φ T hT.le)
      (planarNaturalPathFiltration T) (P:Measure _) := by
  obtain ⟨A,hA⟩:=hφ.continuous.bounded_above_of_compact_support hcφ
  obtain ⟨B,hB,L,hb⟩:=d.generator_compact_test_bounds_lipschitz K hK L₀ hbd hLd hbc hLc φ hφ hcφ
  apply d.pathGeneratorCompensated_martingale_of_residuals φ hφ A B hB hA L
    (hb.mono (fun s hs=>hs.1)) (hb.mono (fun s hs=>hs.2)) T hT.le P _ hp
  intro s t hst F hpast
  exact (d.euler_generator_past_observations_vanish ε K T hε hK hT L₀ hbd hLd hbc hLc hell
    φ hφ hcφ μ₀ s t hst F hpast).comp hσ.tendsto_atTop

end PlanarCoefficientField
end
end LSV
