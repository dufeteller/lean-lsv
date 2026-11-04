import LSV.PlanarCoefficientField
import LSV.ScalarPathGeneratorAction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- Integration along a planar continuous path, with the original Borel
time coordinate left unchanged. -/
def planarPathCoefficientIntegral (c : ℝ×(ℝ×ℝ)→ℝ) (T : ℝ) (hT : 0≤T)
    (t : ℝ) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : ℝ :=
  ∫ s in Ioc 0 t,c (s,f (scalarTimeClamp T hT s))

/-- A bounded measurable coefficient is integrable along every measurable
spatial path. The exceptional set depends only on time, not on the path. -/
theorem planar_coefficient_along_measurable_integrable
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (f : ℝ→ℝ×ℝ) (hf : Measurable f) (t : ℝ) :
    IntegrableOn (fun s=>c (s,f s)) (Ioc 0 t) := by
  apply Integrable.mono' (integrable_const B)
    (hc.comp (measurable_id.prodMk hf)).aestronglyMeasurable
  filter_upwards [hb.filter_mono (ae_restrict_le (s:=Ioc 0 t))] with s hs
  exact hs (f s)

theorem planarPathCoefficientIntegral_integrable
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (T : ℝ) (hT : 0≤T) (t : ℝ) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    IntegrableOn (fun s=>c (s,f (scalarTimeClamp T hT s))) (Ioc 0 t) :=
  planar_coefficient_along_measurable_integrable c hc B hb _ (by fun_prop) t

theorem planarPathCoefficientIntegral_bound
    (c : ℝ×(ℝ×ℝ)→ℝ) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    ‖planarPathCoefficientIntegral c T hT t f‖≤t*B := by
  have hh : ∀ᵐs∂volume.restrict (Ioc 0 t),‖c (s,f (scalarTimeClamp T hT s))‖≤B := by
    filter_upwards [hb.filter_mono (ae_restrict_le (s:=Ioc 0 t))] with s hs
    exact hs _
  have hn:=norm_integral_le_of_norm_le_const hh
  simpa only [planarPathCoefficientIntegral,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ht,mul_comm] using hn

/-- Uniform spatial Lipschitz continuity is enough to make the integrated
coefficient Lipschitz in the uniform path metric, even with Borel time dependence. -/
theorem planarPathCoefficientIntegral_dist_bound
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B) (L : ℝ≥0)
    (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t)
    (f g : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    dist (planarPathCoefficientIntegral c T hT t f)
      (planarPathCoefficientIntegral c T hT t g)≤t*(L:ℝ)*dist f g := by
  have hh : ∀ᵐs∂volume.restrict (Ioc 0 t),
      ‖c (s,f (scalarTimeClamp T hT s))-c (s,g (scalarTimeClamp T hT s))‖≤
        (L:ℝ)*dist f g := by
    filter_upwards [hL.filter_mono (ae_restrict_le (s:=Ioc 0 t))] with s hs
    have he:=hs.dist_le_mul (f (scalarTimeClamp T hT s)) (g (scalarTimeClamp T hT s))
    rw [dist_eq_norm] at he
    exact he.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) L.coe_nonneg)
  rw [dist_eq_norm]
  unfold planarPathCoefficientIntegral
  rw [←integral_sub (planarPathCoefficientIntegral_integrable c hc B hb T hT t f)
    (planarPathCoefficientIntegral_integrable c hc B hb T hT t g)]
  have hn:=norm_integral_le_of_norm_le_const hh
  simpa only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal ht,mul_assoc,mul_comm,mul_left_comm] using hn

theorem planarPathCoefficientIntegral_lipschitz
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B) (L : ℝ≥0)
    (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t) :
    LipschitzWith (t*(L:ℝ)).toNNReal (planarPathCoefficientIntegral c T hT t) :=
  LipschitzWith.of_dist_le' (planarPathCoefficientIntegral_dist_bound c hc B hb L hL T hT t ht)

theorem planarPathCoefficientIntegral_continuous
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B) (L : ℝ≥0)
    (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t) :
    Continuous (planarPathCoefficientIntegral c T hT t) :=
  (planarPathCoefficientIntegral_lipschitz c hc B hb L hL T hT t ht).continuous

/-- Narrow convergence of actual planar path laws passes these coefficient
integrals to the same limit law. No moment of the initial state is used. -/
theorem planarPathCoefficientIntegral_tendsto
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B) (L : ℝ≥0)
    (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (Pn : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hlim : Tendsto Pn atTop (𝓝 P)) :
    Tendsto (fun n=>∫ f,planarPathCoefficientIntegral c T hT t f ∂(Pn n : Measure _))
      atTop (𝓝 (∫ f,planarPathCoefficientIntegral c T hT t f ∂(P : Measure _))) := by
  let F : C(Icc (0:ℝ) T,ℝ×ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨planarPathCoefficientIntegral c T hT t,
      planarPathCoefficientIntegral_continuous c hc B hb L hL T hT t ht⟩ (2*t*B)
    (fun f g=>by
      change dist (planarPathCoefficientIntegral c T hT t f)
        (planarPathCoefficientIntegral c T hT t g)≤2*t*B
      rw [Real.dist_eq]
      have hf:=planarPathCoefficientIntegral_bound c B hb T hT t ht f
      have hg:=planarPathCoefficientIntegral_bound c B hb T hT t ht g
      rw [Real.norm_eq_abs] at hf hg
      exact (abs_sub _ _).trans (by linarith))
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).continuousAt.tendsto.comp hlim

namespace PlanarCoefficientField

theorem path_drift_integral_continuous (d : PlanarCoefficientField) (B : ℝ) (L : ℝ≥0)
    (hb : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤B)
    (hL : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t) (i : Fin 2) :
    Continuous (planarPathCoefficientIntegral (d.drift i) T hT t) :=
  planarPathCoefficientIntegral_continuous _ (d.drift_measurable i) B
    (hb.mono (fun s hs=>hs i)) L (hL.mono (fun s hs=>hs i)) T hT t ht

theorem path_covariance_integral_continuous (d : PlanarCoefficientField) (B : ℝ) (L : ℝ≥0)
    (hb : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤B)
    (hL : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t) (i : Fin 3) :
    Continuous (planarPathCoefficientIntegral (d.covariance i) T hT t) :=
  planarPathCoefficientIntegral_continuous _ (d.covariance_measurable i) B
    (hb.mono (fun s hs=>hs i)) L (hL.mono (fun s hs=>hs i)) T hT t ht

end PlanarCoefficientField
end
end LSV
