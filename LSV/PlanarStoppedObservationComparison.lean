import LSV.PlanarKilledObservationError
import LSV.PlanarObservationExitError

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section

/-- A test observation with both endpoints and generator primitives
stopped at the same first exit. -/
def planarStoppedTestObservation (T:ℝ) (hT:0≤T) (R:ℝ)
    (φ:ℝ×ℝ→ℝ) (F:ℝ×(ℝ×ℝ)→ℝ) (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ℝ)
    (s t:Icc (0:ℝ) T) (u:C(Icc (0:ℝ) T,ℝ×ℝ)) : ℝ :=
  B u*(φ (u (min t (planarPathExit T hT R u)))-φ (u (min s (planarPathExit T hT R u)))-
    planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u+
    planarPathCoefficientIntegral F T hT (min s (planarPathExit T hT R u)) u)

theorem planarStoppedTestObservation_integrable (T:ℝ) (hT:0≤T)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R:ℝ)
    (φ:(ℝ×ℝ)→ᵇℝ) (F:ℝ×(ℝ×ℝ)→ℝ) (hF:Measurable F)
    (hiF:Integrable F (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (s t:Icc (0:ℝ) T) :
    Integrable (planarStoppedTestObservation T hT R φ F B s t)
      (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
  have hφi (v:Icc (0:ℝ) T) : Integrable
      (fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>φ (u (min v (planarPathExit T hT R u)))) (P:Measure _) := by
    apply (integrable_const ‖φ‖).mono'
      (φ.continuous.measurable.comp ((ContinuousMap.measurable_eval v).comp
        (planarExitStoppedPath_measurable T hT R))).aestronglyMeasurable
    exact ae_of_all _ (fun u=>φ.norm_coe_le_norm _)
  have hI (v:Icc (0:ℝ) T) := (planarKilledPrimitive_L1_bound T hT P R F hF hiF v).1
  exact ((((hφi t).sub (hφi s)).sub (hI t)).add (hI s)).bdd_mul
    B.continuous.measurable.aestronglyMeasurable (ae_of_all _ B.norm_coe_le_norm)

/-- Two stopped generator observations differ by at most twice the
occupation coefficient error times the norm of the past observation. -/
theorem planarStoppedTestObservation_error (T:ℝ) (hT:0≤T)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R:ℝ)
    (φ:(ℝ×ℝ)→ᵇℝ) (F G:ℝ×(ℝ×ℝ)→ℝ) (hF:Measurable F) (hG:Measurable G)
    (hiF:Integrable F (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (hiG:Integrable G (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (s t:Icc (0:ℝ) T) :
    |(∫u,planarStoppedTestObservation T hT R φ G B s t u ∂(P:Measure _))-
      (∫u,planarStoppedTestObservation T hT R φ F B s t u ∂(P:Measure _))|≤
      2*‖B‖*(∫w,|F w-G w| ∂planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩) := by
  let D := fun (v:Icc (0:ℝ) T) (u:C(Icc (0:ℝ) T,ℝ×ℝ))=>B u*(
    planarPathCoefficientIntegral F T hT (min v (planarPathExit T hT R u)) u-
    planarPathCoefficientIntegral G T hT (min v (planarPathExit T hT R u)) u)
  have hDi (v:Icc (0:ℝ) T) : Integrable (D v) (P:Measure _) :=
    ((planarKilledPrimitive_L1_bound T hT P R F hF hiF v).1.sub
      (planarKilledPrimitive_L1_bound T hT P R G hG hiG v).1).bdd_mul
        B.continuous.measurable.aestronglyMeasurable (ae_of_all _ B.norm_coe_le_norm)
  have hfun : (fun u=>planarStoppedTestObservation T hT R φ G B s t u-
      planarStoppedTestObservation T hT R φ F B s t u)=(fun u=>D t u-D s u) := by
    funext u
    dsimp [planarStoppedTestObservation,D]
    ring
  rw [←integral_sub (planarStoppedTestObservation_integrable T hT P R φ G hG hiG B s t)
    (planarStoppedTestObservation_integrable T hT P R φ F hF hiF B s t),hfun,
      integral_sub (hDi t) (hDi s)]
  have h₁ := planarKilledPrimitive_observation_error T hT P R F G hF hG hiF hiG B t
  have h₂ := planarKilledPrimitive_observation_error T hT P R F G hF hG hiF hiG B s
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- In particular the continuous replacement of a stopped martingale
observation has its expectation controlled by the actual occupation error. -/
theorem planarStoppedTestObservation_bound_of_zero (T:ℝ) (hT:0≤T)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R:ℝ)
    (φ:(ℝ×ℝ)→ᵇℝ) (F:ℝ×(ℝ×ℝ)→ℝ) (hF:Measurable F)
    (hiF:Integrable F (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (g:(ℝ×(ℝ×ℝ))→ᵇℝ) (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (s t:Icc (0:ℝ) T)
    (hzero:(∫u,planarStoppedTestObservation T hT R φ F B s t u ∂(P:Measure _))=0) :
    |∫u,planarStoppedTestObservation T hT R φ g B s t u ∂(P:Measure _)|≤
      2*‖B‖*(∫w,|F w-g w| ∂planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩) := by
  have hh := planarStoppedTestObservation_error T hT P R φ F g hF g.continuous.measurable hiF
    (g.integrable (μ:=planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩)) B s t
  simpa only [hzero,sub_zero] using hh

end
end LSV
