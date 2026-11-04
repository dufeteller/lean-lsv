import LSV.PlanarContinuousPathTightness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- Exact transfer of a fourth increment to the actual interpolated path
law. This is an equality of nonnegative integrals, with no initial moment. -/
theorem planarGaussianContinuousLaw_fourth_identity
    (d : ℕ→PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (T : ℝ) (N : ℕ) (h : ℝ) (c : ℝ×ℝ→ℝ) (hc : Continuous c)
    (s t : Icc (0:ℝ) T) :
    (∫⁻f,ENNReal.ofReal ((c (f t)-c (f s))^4)
      ∂(planarGaussianContinuousLaw d μ₀ T N h : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=
    ∫⁻z,ENNReal.ofReal ((c (planarPolygonalPath T N h z t)-c (planarPolygonalPath T N h z s))^4)
      ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ→ℝ×ℝ)) := by
  change (∫⁻f,ENNReal.ofReal ((c (f t)-c (f s))^4)
      ∂(planarGaussianTrajectoryLaw d μ₀ : Measure _).map (planarPolygonalPath T N h))=_
  exact lintegral_map (by fun_prop) (planarPolygonalPath_continuous T N h).measurable

/-- The unit-time fourth budget is exactly the original budget times T². -/
theorem planarGaussianUnitLaw_fourth_of_polygonal
    (d : ℕ→PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (T : ℝ) (hT : 0<T) (N : ℕ) (h C : ℝ)
    (c : ℝ×ℝ→ℝ) (hc : Continuous c)
    (hm : ∀s t : Icc (0:ℝ) T,
      (∫⁻z,ENNReal.ofReal ((c (planarPolygonalPath T N h z t)-c (planarPolygonalPath T N h z s))^4)
        ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ→ℝ×ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2))
    (s t : ScalarUnitTime) :
    (∫⁻f,ENNReal.ofReal ((c (f t)-c (f s))^4)
      ∂(planarGaussianUnitLaw d μ₀ T hT N h : Measure C(ScalarUnitTime,ℝ×ℝ)))≤
        ENNReal.ofReal ((C*T^2)*(t.1-s.1)^2) := by
  change (∫⁻f,ENNReal.ofReal ((c (f t)-c (f s))^4)
      ∂(planarGaussianContinuousLaw d μ₀ T N h : Measure _).map (planarPathToUnit T hT))≤_
  rw [lintegral_map (by fun_prop) (planarPathToUnit_continuous T hT).measurable]
  have he:=planarGaussianContinuousLaw_fourth_identity d μ₀ T N h c hc
    (scalarTimeScale T hT s) (scalarTimeScale T hT t)
  change (∫⁻f,ENNReal.ofReal ((c (f (scalarTimeScale T hT t))-c (f (scalarTimeScale T hT s)))^4)
    ∂(planarGaussianContinuousLaw d μ₀ T N h : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤_
  rw [he]
  convert hm (scalarTimeScale T hT s) (scalarTimeScale T hT t) using 1
  congr 1
  change C*T^2*(t.1-s.1)^2=C*(T*t.1-T*s.1)^2
  ring

/-- A real family of interpolated Gaussian chains is tight once its
polygonal coordinate increments have a uniform fourth budget. The initial
law is only a probability, never assumed to have any finite moment. -/
theorem planarGaussianContinuousLaw_isTight_of_polygonal_fourth {ι : Type*}
    (d : ι→ℕ→PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (T : ℝ) (hT : 0<T) (N : ι→ℕ) (h : ι→ℝ) (hh : ∀i,h i≠0)
    (C : ℝ) (hC : 0≤C)
    (hX : ∀i,∀s t : Icc (0:ℝ) T,
      (∫⁻z,ENNReal.ofReal (((planarPolygonalPath T (N i) (h i) z t).1-
        (planarPolygonalPath T (N i) (h i) z s).1)^4)
        ∂(planarGaussianTrajectoryLaw (d i) μ₀ : Measure (ℕ→ℝ×ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2))
    (hY : ∀i,∀s t : Icc (0:ℝ) T,
      (∫⁻z,ENNReal.ofReal (((planarPolygonalPath T (N i) (h i) z t).2-
        (planarPolygonalPath T (N i) (h i) z s).2)^4)
        ∂(planarGaussianTrajectoryLaw (d i) μ₀ : Measure (ℕ→ℝ×ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2)) :
    IsTightMeasureSet (range (fun i=>(planarGaussianContinuousLaw (d i) μ₀ T (N i) (h i) :
      Measure C(Icc (0:ℝ) T,ℝ×ℝ)))) := by
  let P:=fun i=>planarGaussianUnitLaw (d i) μ₀ T hT (N i) (h i)
  have htight : IsTightMeasureSet (range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)))) :=
    planarContinuousPath_isTight_of_fourth_moment P μ₀ (C*T^2) (by positivity)
      (fun i=>planarGaussianUnitLaw_initial (d i) μ₀ T hT (N i) (h i) (hh i))
      (fun i=>planarGaussianUnitLaw_fourth_of_polygonal (d i) μ₀ T hT (N i) (h i) C
        Prod.fst continuous_fst (hX i))
      (fun i=>planarGaussianUnitLaw_fourth_of_polygonal (d i) μ₀ T hT (N i) (h i) C
        Prod.snd continuous_snd (hY i))
  have hm:=htight.map (planarPathFromUnit_continuous T hT)
  have he : Measure.map (planarPathFromUnit T hT) '' range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)))=
      range (fun i=>(planarGaussianContinuousLaw (d i) μ₀ T (N i) (h i) : Measure C(Icc (0:ℝ) T,ℝ×ℝ))) := by
    rw [←range_comp]
    congr 1
    funext i
    exact congrArg (fun ν : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)=>(ν : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))
      (planarGaussianUnitLaw_fromUnit (d i) μ₀ T hT (N i) (h i))
  exact he ▸ hm

end
end LSV
