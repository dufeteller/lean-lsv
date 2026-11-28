import LSV.PlanarPathCoefficientL1Budget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- Bounded joint continuity suffices for continuity of a time primitive
on uniform path space; a spatial Lipschitz estimate is unnecessary. -/
theorem planarPathCoefficientIntegral_continuous_of_boundedContinuous
    (T:ℝ) (hT:0≤T) (g:(ℝ×(ℝ×ℝ))→ᵇℝ) (t:ℝ) :
    Continuous (planarPathCoefficientIntegral g T hT t) := by
  apply continuous_of_dominated (bound:=fun _=>‖g‖)
  · intro u
    exact (g.continuous.measurable.comp
      (measurable_id.prodMk (u.continuous.measurable.comp (scalarTimeClamp T hT).continuous.measurable))).aestronglyMeasurable
  · intro u
    exact ae_of_all _ (fun s=>g.norm_coe_le_norm (s,u (scalarTimeClamp T hT s)))
  · exact integrable_const _
  · exact ae_of_all _ (fun s=>g.continuous.comp (continuous_const.prodMk (by fun_prop)))

theorem planar_continuous_coefficient_observation_bound
    (T:ℝ) (hT:0≤T) (φ:(ℝ×ℝ)→ᵇℝ) (g:(ℝ×(ℝ×ℝ))→ᵇℝ)
    (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (s t:Icc (0:ℝ) T)
    (u:C(Icc (0:ℝ) T,ℝ×ℝ)) :
    |B u*(φ (u t)-φ (u s)-planarPathCoefficientIntegral g T hT t u+
      planarPathCoefficientIntegral g T hT s u)|≤‖B‖*(2*‖φ‖+2*T*‖g‖) := by
  have hbudget : ∀ᵐa∂volume,∀z,‖g (a,z)‖≤‖g‖ := ae_of_all _ (fun a z=>g.norm_coe_le_norm (a,z))
  have hI (v:Icc (0:ℝ) T) (u:C(Icc (0:ℝ) T,ℝ×ℝ)) :
      |planarPathCoefficientIntegral g T hT v u|≤T*‖g‖ :=
    (planarPathCoefficientIntegral_bound g ‖g‖ hbudget T hT v v.2.1 u).trans
      (mul_le_mul_of_nonneg_right v.2.2 (norm_nonneg _))
  rw [abs_mul]
  apply mul_le_mul (B.norm_coe_le_norm u) _ (abs_nonneg _) (norm_nonneg _)
  have h₁ := abs_add_le (φ (u t)-φ (u s)-planarPathCoefficientIntegral g T hT t u)
    (planarPathCoefficientIntegral g T hT s u)
  have h₂ := abs_sub (φ (u t)-φ (u s)) (planarPathCoefficientIntegral g T hT t u)
  have h₃ := abs_sub (φ (u t)) (φ (u s))
  have hpT : |φ (u t)|≤‖φ‖ := φ.norm_coe_le_norm (u t)
  have hpS : |φ (u s)|≤‖φ‖ := φ.norm_coe_le_norm (u s)
  linarith [hpT,hpS,hI t u,hI s u]

/-- Passing bounded continuous coefficient observations to a narrowly
converging path law. Past tests are allowed, but are not needed for this
topological step; they enter the martingale identities separately. -/
theorem planar_continuous_coefficient_observation_tendsto
    (T:ℝ) (hT:0≤T) (φ:(ℝ×ℝ)→ᵇℝ) (g:(ℝ×(ℝ×ℝ))→ᵇℝ)
    (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (s t:Icc (0:ℝ) T)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (Pn:ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (hp:Tendsto Pn atTop (𝓝 P)) :
    Tendsto (fun n=>∫u,B u*(φ (u t)-φ (u s)-planarPathCoefficientIntegral g T hT t u+
      planarPathCoefficientIntegral g T hT s u) ∂(Pn n:Measure C(Icc (0:ℝ) T,ℝ×ℝ))) atTop
        (𝓝 (∫u,B u*(φ (u t)-φ (u s)-planarPathCoefficientIntegral g T hT t u+
          planarPathCoefficientIntegral g T hT s u) ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))) := by
  let O := fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>B u*(φ (u t)-φ (u s)-
    planarPathCoefficientIntegral g T hT t u+planarPathCoefficientIntegral g T hT s u)
  have hO : Continuous O := B.continuous.mul
    ((((φ.continuous.comp (by fun_prop)).sub (φ.continuous.comp (by fun_prop))).sub
      (planarPathCoefficientIntegral_continuous_of_boundedContinuous T hT g t)).add
        (planarPathCoefficientIntegral_continuous_of_boundedContinuous T hT g s))
  let F := BoundedContinuousFunction.ofNormedAddCommGroup O hO (‖B‖*(2*‖φ‖+2*T*‖g‖))
    (planar_continuous_coefficient_observation_bound T hT φ g B s t)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).continuousAt.tendsto.comp hp

end
end LSV
