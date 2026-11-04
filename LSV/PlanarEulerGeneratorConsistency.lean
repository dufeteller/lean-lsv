import LSV.PlanarEulerGeneratorBudget
import LSV.PlanarPathGeneratorProcess
import LSV.PlanarPathMartingaleLimitConsistency
import LSV.PlanarProductObservationError

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The generator compensated test along the true Euler grid. -/
def eulerGeneratorCompensated (d : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ)
    (h : ℝ) (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  φ (z n)-φ (z 0)-planarFrozenCoefficientSum (d.generator φ) h n z

theorem eulerGeneratorCompensated_measurable (d : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (h : ℝ) (n : ℕ) :
    Measurable (d.eulerGeneratorCompensated φ h n) :=
  ((hφ.continuous.measurable.comp (measurable_pi_apply n)).sub
    (hφ.continuous.measurable.comp (measurable_pi_apply 0))).sub
      (planarFrozenCoefficientSum_measurable _ (d.generator_measurable φ hφ) h n)

/-- Spatial interpolation of any Lipschitz test has a true fourth moment
error to the right grid endpoint, uniformly over all observation times. -/
theorem euler_lipschitz_test_right_error (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (φ : ℝ×ℝ→ℝ) (J : ℝ≥0) (hJ : LipschitzWith J φ)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) (t : Icc (0:ℝ) T) :
    (∫⁻z,ENNReal.ofReal ((φ (planarPolygonalPath T (n+1) (planarEulerMesh T n) z t)-
      φ (z (planarEulerRightIndex T n t)))^4)
      ∂(d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀:Measure (ℕ→ℝ×ℝ))) ≤
      ENNReal.ofReal (2*(J:ℝ)^4*(48*Real.exp (K*(Real.sqrt T+1/2)))*(planarEulerMesh T n)^2) := by
  let μ : Measure (ℕ→ℝ×ℝ) := (d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀:Measure _)
  let X := fun i : Fin 2 => fun z : ℕ→ℝ×ℝ =>
    planarPathCoordinate i (planarPolygonalPath T (n+1) (planarEulerMesh T n) z t)-
      planarPathCoordinate i (z (planarEulerRightIndex T n t))
  have hx (i : Fin 2) : Measurable (X i) :=
    ((planarPathCoordinate_continuous i).measurable.comp
      ((ContinuousMap.measurable_eval t).comp (planarPolygonalPath_continuous T (n+1) _).measurable)).sub
        ((planarPathCoordinate_continuous i).measurable.comp (measurable_pi_apply _))
  have hp (z : ℕ→ℝ×ℝ) :
      (φ (planarPolygonalPath T (n+1) (planarEulerMesh T n) z t)-
        φ (z (planarEulerRightIndex T n t)))^4 ≤ (J:ℝ)^4*((X 0 z)^4+(X 1 z)^4) := by
    have h := hJ.norm_sub_le (planarPolygonalPath T (n+1) (planarEulerMesh T n) z t) (z (planarEulerRightIndex T n t))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h 4
    simp only [Real.norm_eq_abs, (by decide : Even (4:ℕ)).pow_abs,mul_pow] at h4
    apply h4.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [X,planarPathCoordinate]
    simp only [Fin.isValue,ite_true,show (1:Fin 2)≠0 by decide,ite_false,
      Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    rcases le_total |(planarPolygonalPath T (n+1) (planarEulerMesh T n) z t).1-
      (z (planarEulerRightIndex T n t)).1|
      |(planarPolygonalPath T (n+1) (planarEulerMesh T n) z t).2-
      (z (planarEulerRightIndex T n t)).2| with hh | hh
    · rw [max_eq_right hh,(by decide : Even (4:ℕ)).pow_abs]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hh,(by decide : Even (4:ℕ)).pow_abs]
      exact le_add_of_nonneg_right (by positivity)
  calc _ ≤ ∫⁻z,ENNReal.ofReal ((J:ℝ)^4*((X 0 z)^4+(X 1 z)^4)) ∂μ :=
      lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hp z))
    _ = ENNReal.ofReal ((J:ℝ)^4)*
      ((∫⁻z,ENNReal.ofReal ((X 0 z)^4) ∂μ)+(∫⁻z,ENNReal.ofReal ((X 1 z)^4) ∂μ)) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤(J:ℝ)^4),
        ENNReal.ofReal_add (by positivity : 0≤(X 0 _)^4) (by positivity : 0≤(X 1 _)^4)]
      rw [lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal ((J:ℝ)^4)*
      (ENNReal.ofReal ((48*Real.exp (K*(Real.sqrt T+1/2)))*(planarEulerMesh T n)^2)+
       ENNReal.ofReal ((48*Real.exp (K*(Real.sqrt T+1/2)))*(planarEulerMesh T n)^2)) :=
      mul_le_mul' le_rfl (add_le_add
        (d.euler_coordinate_right_error ε K T hε hK hT hbd hbc hell μ₀ n 0 t)
        (d.euler_coordinate_right_error ε K T hε hK hT hbd hbc hell μ₀ n 1 t))
    _ = _ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),
        ←ENNReal.ofReal_mul (by positivity : 0≤(J:ℝ)^4)]
      congr 1
      ring

/-- One uniform fourth error connects the actual continuous-path generator
compensation and the cell-frozen compensation of the same Euler trajectory. -/
theorem euler_generator_compensated_consistency (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (J : ℝ≥0) (hJ : LipschitzWith J φ)
    (B : ℝ) (hB : 0≤B) (L : ℝ≥0)
    (hb : ∀ᵐs∂volume,∀z,‖d.generator φ (s,z)‖≤B)
    (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>d.generator φ (s,z))) :
    ∃C : ℝ,0≤C ∧ ∀μ₀ : ProbabilityMeasure (ℝ×ℝ),∀n,∀t : Icc (0:ℝ) T,
      (∫⁻z,ENNReal.ofReal ((d.pathGeneratorCompensated φ T hT.le t
        (planarPolygonalPath T (n+1) (planarEulerMesh T n) z)-
        d.eulerGeneratorCompensated φ (planarEulerMesh T n) (planarEulerRightIndex T n t) z)^4)
        ∂(d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀:Measure (ℕ→ℝ×ℝ))) ≤
        ENNReal.ofReal (C*((planarEulerMesh T n)^2+(planarEulerMesh T n)^4)) := by
  let C0 := 48*Real.exp (K*(Real.sqrt T+1/2))
  let C1 := 2*(J:ℝ)^4*C0
  let C2 := 8*(B^4+(L:ℝ)^4*(2*C0)*T^4)
  have h1 : 0≤C1 := by dsimp [C1,C0]; positivity
  have h2 : 0≤C2 := by dsimp [C2,C0]; positivity
  refine ⟨8*(C1+C2),by positivity,?_⟩
  intro μ₀ n t
  let h:=planarEulerMesh T n
  let j:=planarEulerRightIndex T n t
  let poly:=planarPolygonalPath T (n+1) h
  let μ:Measure (ℕ→ℝ×ℝ):=(d.eulerTrajectoryLaw h μ₀:Measure _)
  have hp:Measurable poly:=(planarPolygonalPath_continuous T (n+1) h).measurable
  have he (z : ℕ→ℝ×ℝ) : d.pathGeneratorCompensated φ T hT.le t (poly z)-
      d.eulerGeneratorCompensated φ h j z = (φ (poly z t)-φ (z j))+
      -(planarPathCoefficientIntegral (d.generator φ) T hT.le t (poly z)-
        planarFrozenCoefficientSum (d.generator φ) h j z) := by
    have hz : poly z ⟨0,⟨le_rfl,hT.le⟩⟩=z 0 := by
      simpa only [Nat.cast_zero,zero_mul] using planarPolygonalPath_grid T (n+1) 0
        (Nat.zero_le _) h (planarEulerMesh_pos T hT n).ne' z (by simpa using hT.le)
    simp only [pathGeneratorCompensated,eulerGeneratorCompensated,hz]
    ring
  have hx:Measurable (fun z=>φ (poly z t)-φ (z j)) :=
    (hφ.continuous.measurable.comp ((ContinuousMap.measurable_eval t).comp hp)).sub
      (hφ.continuous.measurable.comp (measurable_pi_apply j))
  have hy:Measurable (fun z=>-(planarPathCoefficientIntegral (d.generator φ) T hT.le t (poly z)-
      planarFrozenCoefficientSum (d.generator φ) h j z)) :=
    (((planarPathCoefficientIntegral_continuous _ (d.generator_measurable φ hφ) B hb L hL
      T hT.le t t.2.1).measurable.comp hp).sub
        (planarFrozenCoefficientSum_measurable _ (d.generator_measurable φ hφ) h j)).neg
  have hneg : (∫⁻z,ENNReal.ofReal ((-(planarPathCoefficientIntegral (d.generator φ) T hT.le t (poly z)-
      planarFrozenCoefficientSum (d.generator φ) h j z))^4) ∂μ)≤ENNReal.ofReal (C2*(h^2+h^4)) := by
    simpa only [neg_pow,show (-1:ℝ)^4=1 by norm_num,one_mul] using
      d.euler_path_coefficient_consistency ε K T hε hK hbd hbc hell hT μ₀
        (d.generator φ) (d.generator_measurable φ hφ) B hB hb L hL n t
  change (∫⁻z,ENNReal.ofReal ((d.pathGeneratorCompensated φ T hT.le t (poly z)-
      d.eulerGeneratorCompensated φ h j z)^4) ∂μ)≤_
  simp_rw [he]
  apply (lintegral_fourth_add_bound μ _ _ hx hy (C1*h^2) (C2*(h^2+h^4))
    (by positivity) (by positivity)
    (d.euler_lipschitz_test_right_error ε K T hε hK hT hbd hbc hell φ J hJ μ₀ n t) hneg).trans
      (ENNReal.ofReal_le_ofReal _)
  nlinarith [mul_nonneg h1 (show 0≤h^4 by positivity)]

end PlanarCoefficientField
end
end LSV
