import LSV.PlanarPathMartingaleLimitMoments
import LSV.PlanarContinuousPastMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- Identification for a fixed path law: fourth moments of displacements
make all coordinate and cross-product tests integrable. The tests are then
extended to the full natural filtration, not only its continuous observables. -/
theorem path_covariance_martingales_of_past_tests (d : PlanarCoefficientField)
    (K : ℝ) (hK : 0≤K) (L : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (T : ℝ) (hT : 0≤T) (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (C : ℝ) (hC : 0≤C)
    (hm : ∀i : Fin 2,∀t : Icc (0:ℝ) T,
      (∫⁻f,ENNReal.ofReal ((planarPathCoordinate i (f t)-
        planarPathCoordinate i (f ⟨0,⟨le_rfl,hT⟩⟩))^4)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal C)
    (htest : ∀s t : Icc (0:ℝ) T,s≤t→∀F : C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ,
      PlanarPathPast s F→
      (∀i : Fin 2,(∫f,F f*(d.pathCompensated T hT i t f-d.pathCompensated T hT i s f)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0) ∧
      (∫f,F f*(d.pathProductCompensated T hT 0 0 0 t f-d.pathProductCompensated T hT 0 0 0 s f)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0 ∧
      (∫f,F f*(d.pathProductCompensated T hT 0 1 1 t f-d.pathProductCompensated T hT 0 1 1 s f)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0 ∧
      (∫f,F f*(d.pathProductCompensated T hT 1 1 2 t f-d.pathProductCompensated T hT 1 1 2 s f)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0) :
    (∀i : Fin 2,Martingale (d.pathCompensated T hT i) (planarNaturalPathFiltration T)
      (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ))) ∧
    Martingale (d.pathProductCompensated T hT 0 0 0) (planarNaturalPathFiltration T)
      (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) ∧
    Martingale (d.pathProductCompensated T hT 0 1 1) (planarNaturalPathFiltration T)
      (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) ∧
    Martingale (d.pathProductCompensated T hT 1 1 2) (planarNaturalPathFiltration T)
      (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
  have hM:=d.pathCompensated_continuous K L hbd hLd T hT
  have hA:=d.pathCovariance_continuous K L hbc hLc T hT
  have hQ:=d.pathProductCompensated_continuous K L hbd hLd hbc hLc T hT
  have hi (i : Fin 2) (t : Icc (0:ℝ) T) :
      MemLp (d.pathCompensated T hT i t) 2 (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
    have he:=d.pathCompensated_fourth_bound K hK hbd T hT P i t
      (d.path_drift_integral_continuous K L hbd hLd T hT t t.2.1 i) C hC (hm i t)
    exact (fourth_error_lower_moments _ _ (hM i t).measurable _ (by positivity) he).1
  have hiA (k : Fin 3) (t : Icc (0:ℝ) T) :
      Integrable (d.pathCovariance T hT k t) (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
    apply Integrable.mono' (integrable_const (T*K)) (hA k t).aestronglyMeasurable
    exact ae_of_all _ (fun f=>d.pathCovariance_bound K hK hbc T hT k t f)
  have hiQ (i j : Fin 2) (k : Fin 3) (t : Icc (0:ℝ) T) :
      Integrable (d.pathProductCompensated T hT i j k t) (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) :=
    ((hi i t).integrable_mul (hi j t)).sub (hiA k t)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact planarPath_martingale_of_continuous_past_tests T P _ (hM i)
      (d.pathCompensated_past T hT i) (fun t=>(hi i t).integrable (by norm_num))
      (fun s t hst F hF=>(htest s t hst F hF).1 i)
  · exact planarPath_martingale_of_continuous_past_tests T P _ (hQ 0 0 0)
      (d.pathProductCompensated_past T hT 0 0 0) (hiQ 0 0 0)
      (fun s t hst F hF=>(htest s t hst F hF).2.1)
  · exact planarPath_martingale_of_continuous_past_tests T P _ (hQ 0 1 1)
      (d.pathProductCompensated_past T hT 0 1 1) (hiQ 0 1 1)
      (fun s t hst F hF=>(htest s t hst F hF).2.2.1)
  · exact planarPath_martingale_of_continuous_past_tests T P _ (hQ 1 1 2)
      (d.pathProductCompensated_past T hT 1 1 2) (hiQ 1 1 2)
      (fun s t hst F hF=>(htest s t hst F hF).2.2.2)

end PlanarCoefficientField
end
end LSV
