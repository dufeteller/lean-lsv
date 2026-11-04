import LSV.PlanarPathMartingaleLimitVanishing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- All five martingale test identities for the SAME subsequential
Euler limit. The identities are derived from the actual discrete
martingales, spatial freezing consistency and uniform integrability. -/
theorem euler_limit_past_martingale_identities (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T) (L : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hp : Tendsto (fun n=>d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀) atTop (𝓝 P))
    (s t : Icc (0:ℝ) T) (hst : s≤t)
    (F : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ) (hpast : PlanarPathPast s F) :
    (∀i : Fin 2,(∫f,F f*(d.pathCompensated T hT.le i t f-d.pathCompensated T hT.le i s f)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0) ∧
    (∫f,F f*(d.pathProductCompensated T hT.le 0 0 0 t f-d.pathProductCompensated T hT.le 0 0 0 s f)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0 ∧
    (∫f,F f*(d.pathProductCompensated T hT.le 0 1 1 t f-d.pathProductCompensated T hT.le 0 1 1 s f)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0 ∧
    (∫f,F f*(d.pathProductCompensated T hT.le 1 1 2 t f-d.pathProductCompensated T hT.le 1 1 2 s f)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0 := by
  have hz00:=d.euler_past_observations_vanish ε K T hε hK hT L hbd hLd hbc hLc hell μ₀
    s t hst F hpast 0 0 0 (Or.inl ⟨rfl,rfl,rfl⟩)
  have hz01:=d.euler_past_observations_vanish ε K T hε hK hT L hbd hLd hbc hLc hell μ₀
    s t hst F hpast 0 1 1 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  have hz11:=d.euler_past_observations_vanish ε K T hε hK hT L hbd hLd hbc hLc hell μ₀
    s t hst F hpast 1 1 2 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
  have he00:=d.euler_martingale_observations_tendsto ε K T hε hK hT L hbd hLd hbc hLc hell
    μ₀ σ P hp s t F 0 0 0
  have he01:=d.euler_martingale_observations_tendsto ε K T hε hK hT L hbd hLd hbc hLc hell
    μ₀ σ P hp s t F 0 1 1
  have he11:=d.euler_martingale_observations_tendsto ε K T hε hK hT L hbd hLd hbc hLc hell
    μ₀ σ P hp s t F 1 1 2
  refine ⟨?_,tendsto_nhds_unique he00.2 (hz00.2.comp hσ.tendsto_atTop),
    tendsto_nhds_unique he01.2 (hz01.2.comp hσ.tendsto_atTop),
    tendsto_nhds_unique he11.2 (hz11.2.comp hσ.tendsto_atTop)⟩
  intro i
  fin_cases i
  · exact tendsto_nhds_unique he00.1 (hz00.1.comp hσ.tendsto_atTop)
  · exact tendsto_nhds_unique he11.1 (hz11.1.comp hσ.tendsto_atTop)

end PlanarCoefficientField
end
end LSV
