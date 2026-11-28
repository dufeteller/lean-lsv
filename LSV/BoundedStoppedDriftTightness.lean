import LSV.PlanarKilledOccupationL1
import LSV.PlanarPathMartingaleTime
import LSV.ScalarFiniteHorizonTightness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- The stopped primitive is Borel at every time, including for Borel
coefficients. This does not assert continuity of the first-exit map. -/
theorem planarKilledPrimitive_measurable (T : ℝ) (hT : 0≤T) (R : ℝ)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (t : Icc (0:ℝ) T) :
    Measurable (fun f : C(Icc (0:ℝ) T,ℝ×ℝ) =>
      planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f) := by
  let E := {w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) | PlanarPathAlive R (scalarTimeClamp T hT w.1) w.2}
  let G := E.indicator (fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) =>
    F (w.1,w.2 (scalarTimeClamp T hT w.1)))
  have hG : Measurable G :=
    (hF.comp (measurable_fst.prodMk (by fun_prop))).indicator
      (planarPathAlive_clamp_measurableSet T hT R)
  have hm := (hG.stronglyMeasurable.integral_prod_left'
    (μ:=volume.restrict (Ioc (0:ℝ) t.1))).measurable
  have he : (fun f : C(Icc (0:ℝ) T,ℝ×ℝ) => ∫s in Ioc (0:ℝ) t.1,G (s,f)) =
      (fun f => planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f) := by
    funext f
    calc
      _ = ∫s in Ioc (0:ℝ) t.1,
          {g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
            (fun g=>F (s,g (scalarTimeClamp T hT s))) f := by
        apply integral_congr_ae
        exact ae_of_all _ (fun s => by
          by_cases ha : PlanarPathAlive R (scalarTimeClamp T hT s) f <;> simp [G,E,ha])
      _ = _ := planarKilledOccupation_path_primitive T hT R t F f
  exact he ▸ hm

/-- A genuine path-valued stopped drift, constructed by time integration. -/
def boundedStoppedDriftPath (T : ℝ) (hT : 0≤T) (R : ℝ)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume,∀z,‖F (s,z)‖≤K)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : C(Icc (0:ℝ) T,ℝ) :=
  ⟨fun t=>planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f,
    (planarPathCoefficientIntegral_continuous_time F hF K hK hb T hT f).comp
      (continuous_id.min continuous_const)⟩

theorem boundedStoppedDriftPath_measurable (T : ℝ) (hT : 0≤T) (R : ℝ)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume,∀z,‖F (s,z)‖≤K) :
    Measurable (boundedStoppedDriftPath T hT R F hF K hK hb) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact planarKilledPrimitive_measurable T hT R F hF t

theorem boundedStoppedDriftPath_increment (T : ℝ) (hT : 0≤T) (R : ℝ)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume,∀z,‖F (s,z)‖≤K)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) (s t : Icc (0:ℝ) T) :
    |boundedStoppedDriftPath T hT R F hF K hK hb f t-
      boundedStoppedDriftPath T hT R F hF K hK hb f s|≤K*|t.1-s.1| := by
  have hm : |min t.1 (planarPathExit T hT R f).1-
      min s.1 (planarPathExit T hT R f).1|≤|t.1-s.1| := by
    have hh := abs_min_sub_min_le_max t.1 (planarPathExit T hT R f).1 s.1 (planarPathExit T hT R f).1
    rw [sub_self,abs_zero,max_eq_left (abs_nonneg (t.1-s.1))] at hh
    exact hh
  exact (planarPathCoefficientIntegral_time_bound F hF K hb T hT
    (min s (planarPathExit T hT R f)) (min t (planarPathExit T hT R f))
    (min s (planarPathExit T hT R f)).2.1 (min t (planarPathExit T hT R f)).2.1 f).trans
      (mul_le_mul_of_nonneg_left hm hK)

/-- A common bound on the clipped drifts gives tightness for their actual
stopped primitives, uniformly over the path laws and exit radii. No initial
price moment, spatial derivative or spatial continuity is used. -/
theorem bounded_stopped_drift_laws_isTight {ι : Type*} (T : ℝ) (hT : 0<T)
    (P : ι→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ι→ℝ)
    (F : ι→ℝ×(ℝ×ℝ)→ℝ) (hF : ∀i,Measurable (F i))
    (K : ℝ) (hK : 0≤K) (hb : ∀i,∀ᵐs∂volume,∀z,‖F i (s,z)‖≤K) :
    IsTightMeasureSet (range (fun i=>(P i:Measure _).map
      (boundedStoppedDriftPath T hT.le (R i) (F i) (hF i) K hK (hb i)))) := by
  let B := fun i=>boundedStoppedDriftPath T hT.le (R i) (F i) (hF i) K hK (hb i)
  have hBm (i) : Measurable (B i) := boundedStoppedDriftPath_measurable _ _ _ _ _ _ _ _
  let Q := fun i=>(P i).map (B i)
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0,by infer_instance⟩
  have hinit (i) : (Q i).map (fun g=>g ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ := by
    apply Subtype.ext
    change ((P i:Measure _).map (B i)).map (fun g=>g ⟨0,⟨le_rfl,hT.le⟩⟩)=Measure.dirac 0
    rw [Measure.map_map (ContinuousMap.measurable_eval _) (hBm i)]
    have hz : (fun u=>B i u ⟨0,⟨le_rfl,hT.le⟩⟩)=(fun _=>0) := by
      funext u
      simp [B,boundedStoppedDriftPath,planarPathCoefficientIntegral]
    exact (Measure.map_congr (ae_of_all _ (congrFun hz))).trans (by simp [Measure.map_const])
  apply continuousPath_finiteHorizon_isTight_of_fourth_moment T hT Q μ₀
    (K^4*T^2) (by positivity) hinit
  intro i s t
  change (∫⁻g,ENNReal.ofReal ((g t-g s)^4) ∂(P i:Measure _).map (B i))≤_
  rw [lintegral_map (by fun_prop) (hBm i)]
  have hb4 (u) : (B i u t-B i u s)^4≤K^4*T^2*(t.1-s.1)^2 := by
    have hh := boundedStoppedDriftPath_increment T hT.le (R i) (F i) (hF i) K hK (hb i) u s t
    have hdt : |t.1-s.1|≤T := abs_le.mpr ⟨by linarith [s.2.2,t.2.1],by linarith [t.2.2,s.2.1]⟩
    have hp := pow_le_pow_left₀ (abs_nonneg _) hh 4
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdt 2
    have habs4 (x:ℝ) : |x|^4=x^4 := by nlinarith [sq_abs x, sq_nonneg (x^2)]
    rw [habs4] at hp
    rw [sq_abs] at hsq
    calc
      _ ≤ (K*|t.1-s.1|)^4 := hp
      _ = K^4*(t.1-s.1)^2*(t.1-s.1)^2 := by rw [mul_pow,habs4]; ring
      _ ≤ K^4*T^2*(t.1-s.1)^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg _)
  exact (lintegral_mono (fun u=>ENNReal.ofReal_le_ofReal (hb4 u))).trans_eq (by simp)

end
end LSV
