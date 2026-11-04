import LSV.PlanarPathMartingaleLimitMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

section CoefficientBounds
variable (d : PlanarCoefficientField) (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T)
  (L : ℝ≥0)
  (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
  (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
  (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
  (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
  (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
    ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
      d.covariance 2 (s,z)*v^2)
include hε hK hT hbd hbc hell

/-- Every actual Euler law has a uniform anchored fourth moment for each
coordinate; anchoring removes any need for a moment of the initial law. -/
theorem eulerContinuousLaw_anchored_fourth (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) (i : Fin 2) (u : Icc (0:ℝ) T) :
    (∫⁻f,ENNReal.ofReal ((planarPathCoordinate i (f u)-
      planarPathCoordinate i (f ⟨0,⟨le_rfl,hT.le⟩⟩))^4)
      ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
      ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*T^2) := by
  have hm (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1)):=
    d.eulerContinuousLaw_coordinate_fourth ε K (planarEulerMesh T n) T hε hK
      (planarEulerMesh_pos T hT n) hbd hbc hell μ₀ v hv (n+1) (planarEulerMesh_covers T n).ge
      ⟨0,⟨le_rfl,hT.le⟩⟩ u
  have hb : 48*Real.exp (K*(Real.sqrt T+1/2))*u.1^2≤
      48*Real.exp (K*(Real.sqrt T+1/2))*T^2:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.2.1 u.2.2 2) (by positivity)
  fin_cases i
  · apply (show (∫⁻f,ENNReal.ofReal ((planarPathCoordinate 0 (f u)-
        planarPathCoordinate 0 (f ⟨0,⟨le_rfl,hT.le⟩⟩))^4)
        ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
        ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*u.1^2) from ?_).trans
        (ENNReal.ofReal_le_ofReal hb)
    simpa [planarPathCoordinate] using hm (1,0) (Or.inl rfl)
  · apply (show (∫⁻f,ENNReal.ofReal ((planarPathCoordinate 1 (f u)-
        planarPathCoordinate 1 (f ⟨0,⟨le_rfl,hT.le⟩⟩))^4)
        ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
        ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*u.1^2) from ?_).trans
        (ENNReal.ofReal_le_ofReal hb)
    simpa [planarPathCoordinate] using hm (0,1) (Or.inr rfl)

include hLd hLc

/-- Expectations of the linear and quadratic martingale observations
pass to ANY subsequential limit of the actual Euler laws. The common
second-moment domination is proved, including the mixed product. -/
theorem euler_martingale_observations_tendsto
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (σ : ℕ→ℕ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hp : Tendsto (fun n=>d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀) atTop (𝓝 P))
    (s t : Icc (0:ℝ) T) (F : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ)
    (i j : Fin 2) (k : Fin 3) :
    Tendsto (fun n=>∫f,F f*(d.pathCompensated T hT.le i t f-d.pathCompensated T hT.le i s f)
      ∂(d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))
      atTop (𝓝 (∫f,F f*(d.pathCompensated T hT.le i t f-d.pathCompensated T hT.le i s f)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))) ∧
    Tendsto (fun n=>∫f,F f*(d.pathProductCompensated T hT.le i j k t f-
      d.pathProductCompensated T hT.le i j k s f)
      ∂(d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))
      atTop (𝓝 (∫f,F f*(d.pathProductCompensated T hT.le i j k t f-
        d.pathProductCompensated T hT.le i j k s f)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))) := by
  let C:=48*Real.exp (K*(Real.sqrt T+1/2))*T^2
  have hC : 0≤C:=by dsimp [C]; positivity
  have hM:=d.pathCompensated_continuous K L hbd hLd T hT.le
  have hQ:=d.pathProductCompensated_continuous K L hbd hLd hbc hLc T hT.le
  have hm (n : ℕ):=d.path_martingale_observation_moments K hK L hbd hLd hbc hLc T hT.le
    (d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀) C hC
    (d.eulerContinuousLaw_anchored_fourth ε K T hε hK hT hbd hbc hell μ₀ (σ n)) s t F i j k
  constructor
  · exact probability_integral_tendsto_of_second_moment P _ hp _
      (F.continuous.mul ((hM i t).sub (hM i s))) _ (by positivity) (fun n=>(hm n).1)
  · exact probability_integral_tendsto_of_second_moment P _ hp _
      (F.continuous.mul ((hQ i j k t).sub (hQ i j k s))) _ (by positivity) (fun n=>(hm n).2)

end CoefficientBounds
end PlanarCoefficientField
end
end LSV
