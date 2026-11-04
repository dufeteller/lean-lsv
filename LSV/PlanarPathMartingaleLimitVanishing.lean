import LSV.PlanarPathMartingaleLimitConsistency
import LSV.PlanarProductObservationError
import LSV.PlanarEulerMartingaleTests
import LSV.PlanarEulerCompensatedMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The actual continuous Euler observations have vanishing martingale
residuals. Right grid times preserve the past measurability of F, and all
linear/mixed-product errors are estimated on the same discrete law. -/
theorem euler_past_observations_vanish (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T) (L : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (s t : Icc (0:ℝ) T) (hst : s≤t)
    (F : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ) (hpast : PlanarPathPast s F)
    (i j : Fin 2) (k : Fin 3)
    (hijk : (i=0 ∧ j=0 ∧ k=0) ∨ (i=0 ∧ j=1 ∧ k=1) ∨ (i=1 ∧ j=1 ∧ k=2)) :
    Tendsto (fun n=>∫f,F f*(d.pathCompensated T hT.le i t f-d.pathCompensated T hT.le i s f)
      ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫f,F f*(d.pathProductCompensated T hT.le i j k t f-
      d.pathProductCompensated T hT.le i j k s f)
      ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ))) atTop (𝓝 0) := by
  obtain ⟨C,hC,herr⟩:=d.euler_compensated_consistency ε K T hε hK hT L hbd hLd hbc hLc hell
  let E:=fun n=>C*((planarEulerMesh T n)^2+(planarEulerMesh T n)^4)
  let R:=fun n=>Real.sqrt (Real.sqrt (E n))
  let V:=T*K
  let Q:=fun n=>2*R n*Real.sqrt V+Real.sqrt (E n)+R n
  have hE (n : ℕ):0≤E n:=by dsimp [E]; positivity
  have hE0:Tendsto E atTop (𝓝 0):=by
    simpa [E] using (((planarEulerMesh_tendsto_zero T).pow 2).add
      ((planarEulerMesh_tendsto_zero T).pow 4)).const_mul C
  have hR0:Tendsto R atTop (𝓝 0):=by simpa [R] using hE0.sqrt.sqrt
  have hQ0:Tendsto Q atTop (𝓝 0):=by
    simpa [Q] using (((hR0.const_mul 2).mul_const (Real.sqrt V)).add hE0.sqrt).add hR0
  have hM:=d.pathCompensated_continuous K L hbd hLd T hT.le
  have hA:=d.pathCovariance_continuous K L hbc hLc T hT.le
  have hQ:=d.pathProductCompensated_continuous K L hbd hLd hbc hLc T hT.le
  have hbound (n : ℕ) :
      |∫f,F f*(d.pathCompensated T hT.le i t f-d.pathCompensated T hT.le i s f)
        ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ))|≤2*‖F‖*R n ∧
      |∫f,F f*(d.pathProductCompensated T hT.le i j k t f-d.pathProductCompensated T hT.le i j k s f)
        ∂(d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ))|≤2*‖F‖*Q n := by
    let h:=planarEulerMesh T n
    let J:=fun u : Icc (0:ℝ) T=>planarEulerRightIndex T n u
    let poly:=planarPolygonalPath T (n+1) h
    let μ:Measure (ℕ→ℝ×ℝ):=(d.eulerTrajectoryLaw h μ₀ : Measure _)
    let Y:=fun l : Fin 2=>fun u : Icc (0:ℝ) T=>d.eulerCompensated h (planarCoordinateDirection l) (J u)
    let A:=fun u : Icc (0:ℝ) T=>d.eulerCovarianceSum h k (J u)
    let Z:=fun u : Icc (0:ℝ) T=>fun z=>Y i u z*Y j u z-A u z
    have hh:0<h:=planarEulerMesh_pos T hT n
    have hp:Measurable poly:=(planarPolygonalPath_continuous T (n+1) h).measurable
    have hY (l : Fin 2) (u : Icc (0:ℝ) T) : MemLp (Y l u) 2 μ:=
      (d.eulerCompensated_memLp_four ε K h hε hK hh hbc hell μ₀ (planarCoordinateDirection l) (J u)).mono_exponent (by norm_num)
    have hYm (l : Fin 2) (u : Icc (0:ℝ) T):Measurable (Y l u):=
      d.eulerCompensated_measurable h (planarCoordinateDirection l) (J u)
    have hAi (u : Icc (0:ℝ) T):Integrable (A u) μ:=d.eulerCovarianceSum_integrable h K hh.le hbc μ₀ k (J u)
    have hAm (u : Icc (0:ℝ) T):Measurable (A u):=d.eulerCovarianceSum_measurable h k (J u)
    have hZi (u : Icc (0:ℝ) T):Integrable (Z u) μ:=((hY i u).integrable_mul (hY j u)).sub (hAi u)
    have hV (l : Fin 2) (u : Icc (0:ℝ) T):(∫z,(Y l u z)^2 ∂μ)≤V:=
      d.eulerCompensated_coordinate_second_bound ε K h hε hK hh hbc hell μ₀
        (planarCoordinateDirection l) (planarCoordinateDirection_cases l) (J u) T
        (planarEulerRightTime T hT n u).property.2
    have hi (u : Icc (0:ℝ) T) :
        Integrable (fun z=>d.pathCompensated T hT.le i u (poly z)) μ ∧
        Integrable (fun z=>d.pathProductCompensated T hT.le i j k u (poly z)) μ ∧
        (∫z,|d.pathCompensated T hT.le i u (poly z)-Y i u z| ∂μ)≤R n ∧
        (∫z,|d.pathProductCompensated T hT.le i j k u (poly z)-Z u z| ∂μ)≤Q n := by
      have he:=compensated_product_observation_error μ _ (Y i u) _ (Y j u) _ (A u)
        ((hM i u).measurable.comp hp) (hY i u) (hYm i u)
        ((hM j u).measurable.comp hp) (hY j u) (hYm j u)
        ((hA k u).measurable.comp hp) (hAi u) (hAm u) (E n) V (hE n)
        ((herr μ₀ n u).1 i) ((herr μ₀ n u).1 j) ((herr μ₀ n u).2 k) (hV i u) (hV j u)
      exact ⟨he.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.2⟩
    have hjst:J s≤J t:=Nat.ceil_mono (div_le_div_of_nonneg_right hst hh.le)
    have hz:=d.euler_martingale_path_tests ε K h hε hK hh hbc hell μ₀ T (n+1) (J s) (J t)
      hjst s (planarEulerRightIndex_bounds T hT n s).2.1 F hpast
    have hZzero : (∫z,F (poly z)*(Z t z-Z s z) ∂μ)=0:=by
      rcases hijk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · simpa [Z,Y,A,planarCoordinateDirection,eulerSquareCompensated,eulerProjectedCovarianceSum,pow_two] using hz.2.1 (1,0)
      · simpa [Z,Y,A,planarCoordinateDirection,eulerCrossCompensated] using hz.2.2
      · simpa [Z,Y,A,planarCoordinateDirection,eulerSquareCompensated,eulerProjectedCovarianceSum,pow_two] using hz.2.1 (0,1)
    have hFm:Measurable (fun z=>F (poly z)):=F.continuous.measurable.comp hp
    have hFb (z : ℕ→ℝ×ℝ):|F (poly z)|≤‖F‖:=F.norm_coe_le_norm _
    constructor
    · change |∫f,F f*(d.pathCompensated T hT.le i t f-d.pathCompensated T hT.le i s f) ∂μ.map poly|≤_
      have hobs : StronglyMeasurable (fun f=>F f*(d.pathCompensated T hT.le i t f-
          d.pathCompensated T hT.le i s f)):=
        (F.continuous.mul ((hM i t).sub (hM i s))).stronglyMeasurable
      rw [integral_map_of_stronglyMeasurable hp hobs]
      exact integral_bounded_observation_error μ (fun z=>F (poly z)) _ _ (Y i s) (Y i t) hFm
        (hi s).1 (hi t).1 ((hY i s).integrable (by norm_num)) ((hY i t).integrable (by norm_num))
        ‖F‖ (R n) (norm_nonneg _) hFb (hi s).2.2.1 (hi t).2.2.1 (hz.1 (planarCoordinateDirection i))
    · change |∫f,F f*(d.pathProductCompensated T hT.le i j k t f-
        d.pathProductCompensated T hT.le i j k s f) ∂μ.map poly|≤_
      have hobs : StronglyMeasurable (fun f=>F f*(d.pathProductCompensated T hT.le i j k t f-
          d.pathProductCompensated T hT.le i j k s f)):=
        (F.continuous.mul ((hQ i j k t).sub (hQ i j k s))).stronglyMeasurable
      rw [integral_map_of_stronglyMeasurable hp hobs]
      exact integral_bounded_observation_error μ (fun z=>F (poly z)) _ _ (Z s) (Z t) hFm
        (hi s).2.1 (hi t).2.1 (hZi s) (hZi t) ‖F‖ (Q n) (norm_nonneg _) hFb
        (hi s).2.2.2 (hi t).2.2.2 hZzero
  constructor
  · exact squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using (hbound n).1)
      (by simpa using hR0.const_mul (2*‖F‖))
  · exact squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using (hbound n).2)
      (by simpa using hQ0.const_mul (2*‖F‖))

end PlanarCoefficientField
end
end LSV
