import LSV.BoundedStoppedDriftTightness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Linearity simultaneously at every stopped time follows from
integrability on the killed occupation, even for unbounded coefficients. -/
theorem planarKilledPrimitive_sub_ae (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ)
    (F G : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable F (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (hiG : Integrable G (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩)) :
    ∀ᵐu∂(P:Measure _),∀t:Icc (0:ℝ) T,
      planarPathCoefficientIntegral (fun w=>F w-G w) T hT (min t (planarPathExit T hT R u)) u=
        planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u-
        planarPathCoefficientIntegral G T hT (min t (planarPathExit T hT R u)) u := by
  filter_upwards [(planarKilledOccupation_integrable_path_pairing T hT P R ⟨T,hT,le_rfl⟩ F hF hiF).1,
    (planarKilledOccupation_integrable_path_pairing T hT P R ⟨T,hT,le_rfl⟩ G hG hiG).1] with u hf hg
  intro t
  rw [←planarKilledOccupation_path_primitive T hT R t (fun w=>F w-G w) u,
    ←planarKilledOccupation_path_primitive T hT R t F u,
    ←planarKilledOccupation_path_primitive T hT R t G u]
  have he : (fun s:ℝ=>{g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
      (fun g=>F (s,g (scalarTimeClamp T hT s))-G (s,g (scalarTimeClamp T hT s))) u)=
      (fun s=>{g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
        (fun g=>F (s,g (scalarTimeClamp T hT s))) u-
        {g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
        (fun g=>G (s,g (scalarTimeClamp T hT s))) u) := by
    funext s
    by_cases hs : PlanarPathAlive R (scalarTimeClamp T hT s) u <;> simp [hs]
  rw [he]
  exact integral_sub (hf.mono_set (Ioc_subset_Ioc_right t.2.2))
    (hg.mono_set (Ioc_subset_Ioc_right t.2.2))

/-- The uniform distance of two genuine stopped primitives is bounded by
the total discarded occupation error, on one full-measure event. -/
theorem stopped_primitive_dist_le (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ)
    (F G E : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (hG : Measurable G) (hE : Measurable E)
    (hiF : Integrable F (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (hiG : Integrable G (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (hiE : Integrable E (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (hE0 : ∀w,0≤E w) (hFG : ∀w,|F w-G w|≤E w)
    (X Y : C(Icc (0:ℝ) T,ℝ×ℝ)→C(Icc (0:ℝ) T,ℝ))
    (hX : ∀u t,X u t=planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u)
    (hY : ∀u t,Y u t=planarPathCoefficientIntegral G T hT (min t (planarPathExit T hT R u)) u) :
    ∀ᵐu∂(P:Measure _),dist (X u) (Y u)≤
      planarPathCoefficientIntegral E T hT (planarPathExit T hT R u) u := by
  filter_upwards [planarKilledPrimitive_sub_ae T hT P R F G hF hG hiF hiG,
    planarKilledPrimitive_increment_le T hT P R (fun w=>F w-G w) E (hF.sub hG) hE 0 le_rfl
      hE0 (by simpa using hFG) hiE] with u hsub hi
  have hnonneg : 0≤planarPathCoefficientIntegral E T hT (planarPathExit T hT R u) u :=
    integral_nonneg (fun s=>hE0 _)
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ hnonneg).mpr
  intro t
  change |X u t-Y u t|≤_
  rw [hX,hY,←hsub t]
  have hh := hi ⟨0,⟨le_rfl,hT⟩⟩ t t.2.1
  simpa [planarPathCoefficientIntegral] using hh

end
end LSV
