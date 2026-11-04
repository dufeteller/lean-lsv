import LSV.PlanarPathMartingaleLimitObservations
import LSV.PlanarPathCoefficientIntegralConsistency
import LSV.PlanarEulerCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace LSV
noncomputable section

def planarCoordinateDirection (i : Fin 2) : ℝ×ℝ := if i=0 then (1,0) else (0,1)

theorem planarCoordinateDirection_cases (i : Fin 2) :
    planarCoordinateDirection i=(1,0) ∨ planarCoordinateDirection i=(0,1) := by
  unfold planarCoordinateDirection
  split_ifs <;> simp

theorem planarCoordinateDirection_projection (i : Fin 2) (z : ℝ×ℝ) :
    (planarCoordinateDirection i).1*z.1+(planarCoordinateDirection i).2*z.2=planarPathCoordinate i z := by
  unfold planarCoordinateDirection planarPathCoordinate
  split_ifs <;> simp

namespace PlanarCoefficientField

theorem eulerCompensated_coordinate_displacement (d : PlanarCoefficientField)
    (h : ℝ) (i : Fin 2) (n : ℕ) (z : ℕ→ℝ×ℝ) :
    d.eulerCompensated h (planarCoordinateDirection i) n z=
      planarPathCoordinate i (z n)-planarPathCoordinate i (z 0)-d.eulerDriftSum h i n z := by
  rw [d.eulerCompensated_eq_displacement]
  fin_cases i <;> simp [planarCoordinateDirection,planarPathCoordinate]

section Bounds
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

/-- The interpolation error to the next grid vertex has the correct
fourth-moment order, uniformly over all observation times. -/
theorem euler_coordinate_right_error (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) (i : Fin 2) (t : Icc (0:ℝ) T) :
    (∫⁻z,ENNReal.ofReal ((planarPathCoordinate i
      (planarPolygonalPath T (n+1) (planarEulerMesh T n) z t)-
      planarPathCoordinate i (z (planarEulerRightIndex T n t)))^4)
      ∂(d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀ : Measure (ℕ→ℝ×ℝ)))≤
      ENNReal.ofReal ((48*Real.exp (K*(Real.sqrt T+1/2)))*(planarEulerMesh T n)^2) := by
  let h:=planarEulerMesh T n
  let j:=planarEulerRightIndex T n t
  let u:=planarEulerRightTime T hT n t
  have hh:0<h:=planarEulerMesh_pos T hT n
  have hj:j≤n+1:=(planarEulerRightIndex_bounds T hT n t).1
  have hg (z : ℕ→ℝ×ℝ) : planarPolygonalPath T (n+1) h z u=z j:=
    planarPolygonalPath_grid T (n+1) j hj h hh.ne' z u.property
  have hm:=d.euler_polygonal_path_fourth ε K h T hε hK hh hbd hbc hell μ₀
    (planarCoordinateDirection i) (planarCoordinateDirection_cases i) (n+1)
    (planarEulerMesh_covers T n).ge u t
  simp_rw [planarCoordinateDirection_projection,hg] at hm
  apply hm.trans (ENNReal.ofReal_le_ofReal _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he:=planarEulerRightTime_error T hT n t
  calc (t.1-u.1)^2=(u.1-t.1)^2:=by ring
    _≤h^2:=pow_le_pow_left₀ he.1 he.2 2

include hLd hLc

/-- One common error budget controls every actual compensated coordinate
and covariance primitive, for the same path and the same right grid time. -/
theorem euler_compensated_consistency :
    ∃C : ℝ,0≤C ∧ ∀μ₀ : ProbabilityMeasure (ℝ×ℝ),∀n,∀t : Icc (0:ℝ) T,
      (∀i : Fin 2,
        (∫⁻z,ENNReal.ofReal ((d.pathCompensated T hT.le i t
          (planarPolygonalPath T (n+1) (planarEulerMesh T n) z)-
          d.eulerCompensated (planarEulerMesh T n) (planarCoordinateDirection i)
            (planarEulerRightIndex T n t) z)^4)
          ∂(d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀ : Measure (ℕ→ℝ×ℝ)))≤
          ENNReal.ofReal (C*((planarEulerMesh T n)^2+(planarEulerMesh T n)^4))) ∧
      (∀k : Fin 3,
        (∫⁻z,ENNReal.ofReal ((d.pathCovariance T hT.le k t
          (planarPolygonalPath T (n+1) (planarEulerMesh T n) z)-
          d.eulerCovarianceSum (planarEulerMesh T n) k (planarEulerRightIndex T n t) z)^4)
          ∂(d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀ : Measure (ℕ→ℝ×ℝ)))≤
          ENNReal.ofReal (C*((planarEulerMesh T n)^2+(planarEulerMesh T n)^4))) := by
  let C0:=48*Real.exp (K*(Real.sqrt T+1/2))
  let C1:=8*(K^4+(L:ℝ)^4*(2*C0)*T^4)
  have h0:0≤C0:=by dsimp [C0]; positivity
  have h1:0≤C1:=by dsimp [C1]; positivity
  refine ⟨8*(C0+C1),by positivity,?_⟩
  intro μ₀ n t
  let h:=planarEulerMesh T n
  let j:=planarEulerRightIndex T n t
  let poly:=planarPolygonalPath T (n+1) h
  let μ:Measure (ℕ→ℝ×ℝ):=(d.eulerTrajectoryLaw h μ₀ : Measure _)
  have hh:0<h:=planarEulerMesh_pos T hT n
  have hp:Measurable poly:=(planarPolygonalPath_continuous T (n+1) h).measurable
  have hi (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c)
      (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤K)
      (hl : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z))) :
      (∫⁻z,ENNReal.ofReal ((planarPathCoefficientIntegral c T hT.le t (poly z)-
        planarFrozenCoefficientSum c h j z)^4) ∂μ)≤ENNReal.ofReal (C1*(h^2+h^4)):=
    d.euler_path_coefficient_consistency ε K T hε hK hbd hbc hell hT μ₀ c hc K hK hb L hl n t
  have hbE : C1*(h^2+h^4)≤8*(C0+C1)*(h^2+h^4):=by
    nlinarith [mul_nonneg h0 (show 0≤h^2+h^4 by positivity),
      mul_nonneg h1 (show 0≤h^2+h^4 by positivity)]
  constructor
  · intro i
    have he (z : ℕ→ℝ×ℝ) : d.pathCompensated T hT.le i t (poly z)-
        d.eulerCompensated h (planarCoordinateDirection i) j z=
        (planarPathCoordinate i (poly z t)-planarPathCoordinate i (z j))+
        -(planarPathCoefficientIntegral (d.drift i) T hT.le t (poly z)-
          planarFrozenCoefficientSum (d.drift i) h j z):=by
      rw [d.eulerCompensated_coordinate_displacement]
      have hz : poly z ⟨0,⟨le_rfl,hT.le⟩⟩=z 0:=by
        simpa only [Nat.cast_zero,zero_mul] using
          planarPolygonalPath_grid T (n+1) 0 (Nat.zero_le _) h hh.ne' z (by simpa using hT.le)
      simp only [pathCompensated,hz]
      change (_-_ -_)-(_-_-_) = _+ -(_-_)
      dsimp [eulerDriftSum,planarFrozenCoefficientSum]
      ring
    have hx : Measurable (fun z=>planarPathCoordinate i (poly z t)-planarPathCoordinate i (z j)):=
      ((planarPathCoordinate_continuous i).measurable.comp ((ContinuousMap.measurable_eval t).comp hp)).sub
        ((planarPathCoordinate_continuous i).measurable.comp (measurable_pi_apply j))
    have hy : Measurable (fun z=>-(planarPathCoefficientIntegral (d.drift i) T hT.le t (poly z)-
        planarFrozenCoefficientSum (d.drift i) h j z)):=
      (((d.path_drift_integral_continuous K L hbd hLd T hT.le t t.2.1 i).measurable.comp hp).sub
        (planarFrozenCoefficientSum_measurable _ (d.drift_measurable i) h j)).neg
    have hneg : (∫⁻z,ENNReal.ofReal ((-(planarPathCoefficientIntegral (d.drift i) T hT.le t (poly z)-
      planarFrozenCoefficientSum (d.drift i) h j z))^4) ∂μ)≤ENNReal.ofReal (C1*(h^2+h^4)):=by
      simpa only [neg_pow,show (-1:ℝ)^4=1 by norm_num,one_mul] using
        hi (d.drift i) (d.drift_measurable i) (hbd.mono (fun s hs=>hs i)) (hLd.mono (fun s hs=>hs i))
    change (∫⁻z,ENNReal.ofReal ((d.pathCompensated T hT.le i t (poly z)-
      d.eulerCompensated h (planarCoordinateDirection i) j z)^4) ∂μ)≤
      ENNReal.ofReal (8*(C0+C1)*(h^2+h^4))
    simp_rw [he]
    apply (lintegral_fourth_add_bound μ _ _ hx hy (C0*h^2) (C1*(h^2+h^4))
      (by positivity) (by positivity)
      (d.euler_coordinate_right_error ε K T hε hK hT hbd hbc hell μ₀ n i t) hneg).trans
      (ENNReal.ofReal_le_ofReal _)
    nlinarith [mul_nonneg h0 (show 0≤h^4 by positivity)]
  · intro k
    exact (hi (d.covariance k) (d.covariance_measurable k)
      (hbc.mono (fun s hs=>hs k)) (hLc.mono (fun s hs=>hs k))).trans (ENNReal.ofReal_le_ofReal hbE)

end Bounds
end PlanarCoefficientField
end
end LSV
