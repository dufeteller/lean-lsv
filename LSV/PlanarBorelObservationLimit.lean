import LSV.PlanarStoppedObservationComparison
import LSV.PlanarBorelGeneratorMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section

/-- Two-scale passage of the actual stopped identities to an unbounded
Borel coefficient on the limiting path law. The occupation approximation
and stopped identities remain explicit inputs to be supplied by the LSV
construction. No path-space continuity of the original coefficient is used. -/
theorem planar_borel_observation_limit
    (T:ℝ) (hT:0≤T) (φ:(ℝ×ℝ)→ᵇℝ)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (Pn:ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (hp:Tendsto Pn atTop (𝓝 P))
    (R:ℕ→ℝ)
    (hexit:Tendsto (fun m=>(Pn m:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).real
      {u | ¬PlanarPathAlive (R m) ⟨T,hT,le_rfl⟩ u}) atTop (𝓝 0))
    (f:ℝ×(ℝ×ℝ)→ℝ) (hf:Measurable f)
    (hfi:Integrable f ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))
    (fn:ℕ→ℝ×(ℝ×ℝ)→ℝ) (hfn:∀m,Measurable (fn m))
    (hfni:∀m,Integrable (fn m) (planarKilledOccupation T hT (Pn m) (R m) ⟨T,hT,le_rfl⟩))
    (s t:Icc (0:ℝ) T) (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ)
    (hzero:∀m,(∫u,planarStoppedTestObservation T hT (R m) φ (fn m) B s t u
      ∂(Pn m:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0)
    (happrox:∀δ:ℝ,0<δ→∃g:(ℝ×(ℝ×ℝ))→ᵇℝ,
      (∫w,|f w-g w| ∂((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))≤δ ∧
      ∀ᶠm in atTop,(∫w,|fn m w-g w|
        ∂planarKilledOccupation T hT (Pn m) (R m) ⟨T,hT,le_rfl⟩)≤δ) :
    (∫u,B u*(φ (u t)-φ (u s)-planarPathCoefficientIntegral f T hT t u+
      planarPathCoefficientIntegral f T hT s u) ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0 := by
  let occ := (compactTimeMeasure T)⊗ₘ narrowContinuousKernel
    (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)
  let obs := fun (g:ℝ×(ℝ×ℝ)→ℝ) (u:C(Icc (0:ℝ) T,ℝ×ℝ))=>B u*(φ (u t)-φ (u s)-
    planarPathCoefficientIntegral g T hT t u+planarPathCoefficientIntegral g T hT s u)
  let a := ∫u,obs f u ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))
  change a=0
  have hφi (v:Icc (0:ℝ) T) : Integrable (fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>φ (u v)) (P:Measure _) :=
    (integrable_const ‖φ‖).mono'
      (φ.continuous.measurable.comp (ContinuousMap.measurable_eval v)).aestronglyMeasurable
      (ae_of_all _ (fun u=>φ.norm_coe_le_norm _))
  have hiObs (g:ℝ×(ℝ×ℝ)→ℝ) (hg:Measurable g) (hgi:Integrable g occ) :
      Integrable (obs g) (P:Measure _) :=
    ((((hφi t).sub (hφi s)).sub (planarPathOccupation_primitive_L1_bound T hT P g hg hgi t).1).add
      (planarPathOccupation_primitive_L1_bound T hT P g hg hgi s).1).bdd_mul
        B.continuous.measurable.aestronglyMeasurable (ae_of_all _ B.norm_coe_le_norm)
  have habound (δ:ℝ) (hδ:0<δ) : |a|≤4*‖B‖*δ := by
    obtain ⟨g,herr,happ⟩ := happrox δ hδ
    let Ag := ∫u,obs g u ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))
    have hni := planar_continuous_coefficient_observation_tendsto T hT φ g B s t P Pn hp
    have hrem := planar_continuous_observation_remove_stops T hT φ g B s t Pn R hexit
    have hstop : Tendsto (fun m=>∫u,planarStoppedTestObservation T hT (R m) φ g B s t u
        ∂(Pn m:Measure C(Icc (0:ℝ) T,ℝ×ℝ))) atTop (𝓝 Ag) := by
      have hh := hni.sub hrem
      simp only [sub_zero] at hh
      apply hh.congr'
      exact Eventually.of_forall (fun m=>by dsimp [planarStoppedTestObservation]; ring)
    have hAg : |Ag|≤2*‖B‖*δ := by
      apply le_of_tendsto hstop.abs
      filter_upwards [happ] with m hm
      exact (planarStoppedTestObservation_bound_of_zero T hT (Pn m) (R m) φ (fn m)
        (hfn m) (hfni m) g B s t (hzero m)).trans
          (mul_le_mul_of_nonneg_left hm (by positivity))
    have hgi : Integrable g occ := g.integrable (μ:=occ)
    let D := fun (v:Icc (0:ℝ) T) (u:C(Icc (0:ℝ) T,ℝ×ℝ))=>B u*(
      planarPathCoefficientIntegral f T hT v u-planarPathCoefficientIntegral g T hT v u)
    have hDi (v:Icc (0:ℝ) T) : Integrable (D v) (P:Measure _) :=
      ((planarPathOccupation_primitive_L1_bound T hT P f hf hfi v).1.sub
        (planarPathOccupation_primitive_L1_bound T hT P g g.continuous.measurable hgi v).1).bdd_mul
          B.continuous.measurable.aestronglyMeasurable (ae_of_all _ B.norm_coe_le_norm)
    have hDb (v:Icc (0:ℝ) T) : |∫u,D v u ∂(P:Measure _)|≤‖B‖*δ :=
      (planarPathOccupation_observation_error T hT P f g hf g.continuous.measurable
        hfi hgi B v).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))
    have hfun : obs f=(obs g-D t)+D s := by
      funext u
      dsimp [obs,D]
      ring
    have ha : a=Ag-(∫u,D t u ∂(P:Measure _))+(∫u,D s u ∂(P:Measure _)) := by
      dsimp only [a,Ag]
      rw [hfun]
      exact (integral_add ((hiObs g g.continuous.measurable hgi).sub (hDi t)) (hDi s)).trans
        (congrArg (fun r:ℝ=>r+(∫u,D s u ∂(P:Measure _)))
          (integral_sub (hiObs g g.continuous.measurable hgi) (hDi t)))
    have hdiff : |a-Ag|≤2*‖B‖*δ := by
      have he : a-Ag=-(∫u,D t u ∂(P:Measure _))+(∫u,D s u ∂(P:Measure _)) := by rw [ha]; ring
      rw [he]
      calc
        _ ≤ |-(∫u,D t u ∂(P:Measure _))|+|(∫u,D s u ∂(P:Measure _))| := abs_add_le _ _
        _ = |(∫u,D t u ∂(P:Measure _))|+|(∫u,D s u ∂(P:Measure _))| := by rw [abs_neg]
        _ ≤ _ := by linarith [hDb t,hDb s]
    have hh := abs_add_le (a-Ag) Ag
    have he : (a-Ag)+Ag=a := by ring
    rw [he] at hh
    linarith
  have hlim : Tendsto (fun m:ℕ=>4*‖B‖*((1:ℝ)/(m+1:ℕ))) atTop (𝓝 0) := by
    have hh := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (4*‖B‖)
    simpa only [mul_zero,Function.comp_def] using hh
  have ha0 : |a|≤0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun m=>habound ((1:ℝ)/(m+1:ℕ)) (by positivity))
  exact abs_eq_zero.mp (le_antisymm ha0 (abs_nonneg _))

end
end LSV
