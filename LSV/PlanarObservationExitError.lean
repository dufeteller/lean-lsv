import LSV.PlanarContinuousCoefficientObservation
import LSV.PlanarTightnessFromStopped
import LSV.BoundedStoppedDriftTightness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section

/-- Bounded observations agreeing off a small event have expectations
differing by at most the event probability times twice their bound. -/
theorem bounded_observation_difference_le_bad_probability
    {Ω:Type*} [MeasurableSpace Ω] (P:ProbabilityMeasure Ω)
    (X Y:Ω→ℝ) (hX:Measurable X) (hY:Measurable Y)
    (C:ℝ) (hbX:∀u,‖X u‖≤C) (hbY:∀u,‖Y u‖≤C)
    (bad:Set Ω) (hbad:MeasurableSet bad) (he:∀u,u∉bad→X u=Y u) :
    |(∫u,X u ∂(P:Measure Ω))-(∫u,Y u ∂(P:Measure Ω))|≤2*C*(P:Measure Ω).real bad := by
  have hiX : Integrable X (P:Measure Ω) :=
    (integrable_const C).mono' hX.aestronglyMeasurable (ae_of_all _ hbX)
  have hiY : Integrable Y (P:Measure Ω) :=
    (integrable_const C).mono' hY.aestronglyMeasurable (ae_of_all _ hbY)
  have hfun : (fun u=>X u-Y u)=bad.indicator (fun u=>X u-Y u) := by
    funext u
    by_cases hu:u∈bad
    · simp [hu]
    · simp [hu,he u hu]
  rw [←integral_sub hiX hiY,hfun,integral_indicator hbad]
  have hh := norm_setIntegral_le_of_norm_le_const (μ:=(P:Measure Ω))
    (f:=fun u=>X u-Y u) (C:=2*C) (measure_lt_top _ bad)
      (fun u _=>(norm_sub_le (X u) (Y u)).trans
        ((add_le_add (hbX u) (hbY u)).trans_eq (by ring)))
  exact hh

/-- Removing true exit stops from bounded continuous generator
observations. Only vanishing exit probability is used; the coefficients
are integrated up to t∧τ rather than along a frozen path after τ. -/
theorem planar_continuous_observation_remove_stops
    (T:ℝ) (hT:0≤T) (φ:(ℝ×ℝ)→ᵇℝ) (g:(ℝ×(ℝ×ℝ))→ᵇℝ)
    (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (s t:Icc (0:ℝ) T)
    (P:ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R:ℕ→ℝ)
    (hexit:Tendsto (fun m=>(P m:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).real
      {u | ¬PlanarPathAlive (R m) ⟨T,hT,le_rfl⟩ u}) atTop (𝓝 0)) :
    Tendsto (fun m=>(∫u,B u*(φ (u t)-φ (u s)-planarPathCoefficientIntegral g T hT t u+
      planarPathCoefficientIntegral g T hT s u) ∂(P m:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))-
      (∫u,B u*(φ (u (min t (planarPathExit T hT (R m) u)))-
        φ (u (min s (planarPathExit T hT (R m) u)))-
        planarPathCoefficientIntegral g T hT (min t (planarPathExit T hT (R m) u)) u+
        planarPathCoefficientIntegral g T hT (min s (planarPathExit T hT (R m) u)) u)
        ∂(P m:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))) atTop (𝓝 0) := by
  let X := fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>B u*(φ (u t)-φ (u s)-
    planarPathCoefficientIntegral g T hT t u+planarPathCoefficientIntegral g T hT s u)
  let Y := fun m (u:C(Icc (0:ℝ) T,ℝ×ℝ))=>B u*(φ (u (min t (planarPathExit T hT (R m) u)))-
    φ (u (min s (planarPathExit T hT (R m) u)))-
    planarPathCoefficientIntegral g T hT (min t (planarPathExit T hT (R m) u)) u+
    planarPathCoefficientIntegral g T hT (min s (planarPathExit T hT (R m) u)) u)
  let C := ‖B‖*(2*‖φ‖+2*T*‖g‖)
  have hX : Measurable X := B.continuous.measurable.mul
    ((((φ.continuous.measurable.comp (ContinuousMap.measurable_eval t)).sub
      (φ.continuous.measurable.comp (ContinuousMap.measurable_eval s))).sub
        (planarPathCoefficientIntegral_measurable T hT g g.continuous.measurable t)).add
          (planarPathCoefficientIntegral_measurable T hT g g.continuous.measurable s))
  have hY (m:ℕ) : Measurable (Y m) := by
    have hev (v:Icc (0:ℝ) T) : Measurable (fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>u (min v (planarPathExit T hT (R m) u))) :=
      (ContinuousMap.measurable_eval v).comp (planarExitStoppedPath_measurable T hT (R m))
    exact B.continuous.measurable.mul ((((φ.continuous.measurable.comp (hev t)).sub
      (φ.continuous.measurable.comp (hev s))).sub
        (planarKilledPrimitive_measurable T hT (R m) g g.continuous.measurable t)).add
          (planarKilledPrimitive_measurable T hT (R m) g g.continuous.measurable s))
  have hbX (u) : ‖X u‖≤C := planar_continuous_coefficient_observation_bound T hT φ g B s t u
  have hbY (m) (u) : ‖Y m u‖≤C := planar_continuous_coefficient_observation_bound T hT φ g B
    (min s (planarPathExit T hT (R m) u)) (min t (planarPathExit T hT (R m) u)) u
  have hb (m) : |(∫u,X u ∂(P m:Measure _))-(∫u,Y m u ∂(P m:Measure _))|≤
      2*C*(P m:Measure _).real {u | ¬PlanarPathAlive (R m) ⟨T,hT,le_rfl⟩ u} := by
    apply bounded_observation_difference_le_bad_probability (P m) X (Y m) hX (hY m)
      C hbX (hbY m) _ (planarPathAlive_measurableSet (R m) ⟨T,hT,le_rfl⟩).compl
    intro u hu
    have ha : PlanarPathAlive (R m) ⟨T,hT,le_rfl⟩ u := not_not.mp hu
    have hτ : planarPathExit T hT (R m) u=(⟨T,hT,le_rfl⟩:Icc (0:ℝ) T) :=
      le_antisymm (planarPathExit T hT (R m) u).2.2 (planarPathAlive_le_exit T hT (R m) _ u ha)
    dsimp only [X,Y]
    rw [hτ,min_eq_left t.2.2,min_eq_left s.2.2]
    rw [min_eq_left (show t≤(⟨T,hT,le_rfl⟩:Icc (0:ℝ) T) from t.2.2),
      min_eq_left (show s≤(⟨T,hT,le_rfl⟩:Icc (0:ℝ) T) from s.2.2)]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) (fun m=>hb m)
    (by simpa only [mul_zero] using hexit.const_mul (2*C))

end
end LSV
