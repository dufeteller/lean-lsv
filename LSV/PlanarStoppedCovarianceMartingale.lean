import LSV.PlanarStoppedDriftProductIdentity
import LSV.TimeLawPrimitiveMeasurable
import LSV.LocalizedAEContinuousMartingaleStopping
import LSV.PlanarPathBracketDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Identify the actual covariance compensator on one common bounded
localization. All martingale inputs are first-order or raw generator tests;
the compensated product is a conclusion. -/
theorem planar_covariance_martingale_on_common_stop
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) (c:PlanarCoefficientField)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hi:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Integrable (c.generator ψ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hG:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
    (hD:∀k:Fin 2,Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      c.drift k (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
        ((volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))))
    (hC:∀k:Fin 3,Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      c.covariance k (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
        ((volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))))
    (V:Fin 2→Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ)
    (hVc:∀k u,Continuous (V k · u))
    (heV:∀ᵐu∂(P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)),∀k t,V k t u=c.pathCompensated d.T hT.le k t u)
    (τ:C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T)
    (hτ:IsStoppingTime (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
      (planarNaturalPathFiltration d.T)) (fun u=>(τ u:WithTop (Icc (0:ℝ) d.T))))
    (N:ℕ) (hspace:∀u,τ u≤planarPathExit d.T hT.le (N:ℝ) u)
    (hVM:∀k,Martingale (fun t u=>V k (min t (τ u)) u)
      (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
    (K:ℝ) (hb:∀k t u,‖V k (min t (τ u)) u‖≤K) (i j:Fin 2) :
    Martingale (fun t u=>V i (min t (τ u)) u*V j (min t (τ u)) u-
      c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) (min t (τ u)) u)
      (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) := by
  letI : Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT.le⟩⟩
  let μ:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ):=P
  let ℱ:=relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  let M:=fun k t u=>V k (min t (τ u)) u
  let U:=fun (k:Fin 2) (s:Icc (0:ℝ) d.T) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>c.drift k (s.1,u s)
  let D:=fun k=>stoppedIntegrand (U k) τ
  let q:=fun (s:Icc (0:ℝ) d.T) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>
    c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i j) (s.1,u s)
  let Q:=stoppedIntegrand q τ
  have hMp (k:Fin 2):IsStronglyProgressive ℱ (M k) :=
    (hVM k).stronglyAdapted.isStronglyProgressive_of_continuous
      (fun u=>(hVc k u).comp (continuous_id.min continuous_const))
  have hP (f:ℝ×(ℝ×ℝ)→ℝ) (hf:Measurable f):IsStronglyProgressive ℱ
      (fun (s:Icc (0:ℝ) d.T) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>f (s.1,u s)) := by
    intro t
    exact (planarPathCoefficient_progressive d.T f hf t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hInt (f:ℝ×(ℝ×ℝ)→ℝ)
      (hf:Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>f (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
        ((volume.restrict (Ioc 0 d.T)).prod μ)) :
      Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>d.progressiveRealExtension hT.le
        (fun s u=>f (s.1,u s)) w.1 w.2) ((volume.restrict (Ioc 0 d.T)).prod μ) := by
    apply hf.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    dsimp only [progressiveRealExtension]
    rw [scalarTimeClamp_value d.T hT.le w.1 ⟨hw.1.le,hw.2⟩]
  have hDp (k:Fin 2):IsStronglyProgressive ℱ (D k) :=
    stoppedIntegrand_progressive ℱ (U k) (hP _ (c.drift_measurable k)) τ hτ
  have hQp:IsStronglyProgressive ℱ Q := stoppedIntegrand_progressive ℱ q
    (hP _ (c.covariance_measurable _)) τ hτ
  have hDi (k:Fin 2):Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      d.progressiveRealExtension hT.le (D k) w.1 w.2) ((volume.restrict (Ioc 0 d.T)).prod μ) :=
    d.stoppedIntegrand_integrable_timeLaw hT.le μ ℱ (U k) (hP _ (c.drift_measurable k))
      (hInt _ (hD k)) τ hτ
  have hQi:Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      d.progressiveRealExtension hT.le Q w.1 w.2) ((volume.restrict (Ioc 0 d.T)).prod μ) :=
    d.stoppedIntegrand_integrable_timeLaw hT.le μ ℱ q (hP _ (c.covariance_measurable _))
      (hInt _ (hC _)) τ hτ
  let Y:=d.driftAddedRawProduct hT.le (M i) (M j) (D i) (D j) Q
  have hYm (t:Icc (0:ℝ) d.T):Measurable (Y t) :=
    d.driftAddedRawProduct_measurable hT.le _ _ _ _ _
      (d.progressiveRealExtension_measurable hT.le ℱ _ (hMp i))
      (d.progressiveRealExtension_measurable hT.le ℱ _ (hMp j))
      (d.progressiveRealExtension_measurable hT.le ℱ _ (hDp i))
      (d.progressiveRealExtension_measurable hT.le ℱ _ (hDp j))
      (d.progressiveRealExtension_measurable hT.le ℱ _ hQp)
      (fun s=>((hVM i).stronglyAdapted s).mono (ℱ.le s) |>.measurable)
      (fun s=>((hVM j).stronglyAdapted s).mono (ℱ.le s) |>.measurable) t
  let R:=fun t u=>c.pathCenteredProductGeneratorCompensated d.T hT.le i j
    (min t (planarPathExit d.T hT.le (N:ℝ) u)) u
  have hRM:Martingale R ℱ μ:=d.planar_centered_product_stopped_martingale_of_compact_tests hT c P hi hG N i j
  have hRc:∀ᵐu∂μ,Continuous (R · u):=d.planar_centered_product_stopped_continuous_of_compact_budgets hT c P hi N i j
  have hYe:∀ᵐu∂μ,∀t,Y t u=R (min t (τ u)) u := by
    filter_upwards [heV,(hD i).prod_left_ae,(hD j).prod_left_ae,
      (hC (PlanarCoefficientField.coordinateCovarianceIndex i j)).prod_left_ae] with u hu hbi hbj hcu
    intro t
    have hh:=d.planar_stopped_driftAddedRawProduct_eq hT.le c V τ i j u t hu hbi hbj hcu
    change Y t u=c.pathCenteredProductGeneratorCompensated d.T hT.le i j
      (min (min t (τ u)) (planarPathExit d.T hT.le (N:ℝ) u)) u
    rw [min_eq_left ((min_le_right _ _).trans (hspace u))]
    exact hh
  have hYM:=d.ae_continuous_martingale_stopped_target hT μ ℱ R hRM hRc τ hτ Y hYm hYe
  have hY:Martingale Y ℱ μ := by
    simpa only [ℱ,relativeCompletedFiltration_idempotent] using hYM
  have hB:=d.driftCorrectedProduct_martingale hT.le μ ℱ (M i) (M j) (hVM i) (hVM j)
    (fun u=>(hVc i u).comp (continuous_id.min continuous_const))
    (fun u=>(hVc j u).comp (continuous_id.min continuous_const)) K
    (ae_of_all _ (fun u t=>hb i t u)) (ae_of_all _ (fun u t=>hb j t u))
    (D i) (D j) Q (hDp i) (hDp j) hQp (hDi i) (hDi j) hQi hY
  have heq:(fun t u=>M i t u*M j t u-d.progressivePrimitive hT.le Q t u)=
      (fun t u=>V i (min t (τ u)) u*V j (min t (τ u)) u-
        c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) (min t (τ u)) u) := by
    funext t u
    congr 1
    exact d.planar_stopped_coefficient_primitive_eq hT.le _ τ t u
  rwa [heq] at hB

end OriginalLSVCoefficientValues
end
end LSV
