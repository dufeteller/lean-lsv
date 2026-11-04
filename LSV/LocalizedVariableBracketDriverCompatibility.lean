import LSV.LocalizedVariableBracketCanonical
import LSV.LocalizedStoppedMartingaleLimits

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section

/-- Elementary sums only inspect the driver at times before their evaluation
time. This is an exact pathwise identity, independent of any bracket formula. -/
theorem elementaryMartingaleProcess_eq_before_stop
    {Ω ι : Type*} [LinearOrder ι] (W V : ι→Ω→ℝ)
    (grid : ℕ→ι) (H : ℕ→Ω→ℝ) (N : ℕ) (τ : Ω→ι) (ω:Ω)
    (he : ∀t,t≤τ ω→W t ω=V t ω) (t:ι) (ht:t≤τ ω) :
    elementaryMartingaleProcess W grid H N t ω=elementaryMartingaleProcess V grid H N t ω := by
  unfold elementaryMartingaleProcess
  apply Finset.sum_congr rfl
  intro k hk
  unfold elementaryMartingaleSegment
  rw [he (min t (grid (k+1))) ((min_le_left _ _).trans ht),
    he (min t (grid k)) ((min_le_left _ _).trans ht)]

namespace OriginalLSVCoefficientValues

/-- Bounded progressive integration respects equality of two continuous
martingale drivers before a stopping time. The two bracket densities may be
different; no cross bracket or compatibility of completed integrals is assumed. -/
theorem boundedBracketIntegrals_eq_before_stop
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W V : Icc (0:ℝ) d.T→Ω→ℝ) (θ η : ℝ→Ω→ℝ)
    (hW : Martingale W ℱ μ) (hV : Martingale V ℱ μ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hηm : Measurable (fun w:ℝ×Ω=>η w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hηi : Integrable (fun w:Ω×ℝ=>η w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hηn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤η w.2 w.1)
    (hQW : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hQV : Martingale (fun t ω=>(V t ω)^2-d.bracketDensityPrimitive η t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (hV2 : ∀t,MemLp (V t) 2 μ)
    (hWc : ∀ω,Continuous (W · ω)) (hVc : ∀ω,Continuous (V · ω))
    (U J K : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C)
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ
      (d.progressiveRealExtension hT.le U) J)
    (hK : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ V η
      (d.progressiveRealExtension hT.le U) K)
    (hJM : Martingale J ℱ μ) (hKM : Martingale K ℱ μ)
    (hJc : ∀ω,Continuous (J · ω)) (hKc : ∀ω,Continuous (K · ω))
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (he : ∀ᵐω∂μ,∀t,t≤τ ω→W t ω=V t ω) :
    ∀ᵐω∂μ,∀t,t≤τ ω→J t ω=K t ω := by
  let H:=d.predictablePastAverage hT.le U
  let grid:=d.scalarNormalizationGrid hT.le
  let X:=fun n=>elementaryMartingaleProcess W (grid n) (H n) (n+1)
  let Y:=fun n=>elementaryMartingaleProcess V (grid n) (H n) (n+1)
  have hHa:=d.predictablePastAverage_adapted hT.le ℱ U hU
  have hHb:=d.predictablePastAverage_bound hT U C hC hb
  apply d.continuous_martingale_limits_eq_before_stop hT μ ℱ X Y J K
    (fun n=>elementaryMartingaleProcess_martingale μ ℱ W hW hW2 _
      (d.scalarNormalizationGrid_monotone hT n) _ (hHa n) C (hHb n) _)
    (fun n=>elementaryMartingaleProcess_martingale μ ℱ V hV hV2 _
      (d.scalarNormalizationGrid_monotone hT n) _ (hHa n) C (hHb n) _)
    hJM hKM
    (fun n=>elementaryMartingaleProcess_continuous W hWc _ _ _)
    (fun n=>elementaryMartingaleProcess_continuous V hVc _ _ _)
    hJc hKc
    (fun n=>elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
      (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) C (fun k _=>hHb n k) _)
    (fun n=>elementaryMartingaleProcess_memLp_two μ V hV2 _ _ (n+1)
      (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) C (fun k _=>hHb n k) _)
    (hJ.integral_memLp _) (hK.integral_memLp _)
    (hJ.canonical_approximation (hT:=hT) hJM hW hθm hθi hθn hQW hW2 hU C hC hb _)
    (hK.canonical_approximation (hT:=hT) hKM hV hηm hηi hηn hQV hV2 hU C hC hb _)
    τ hτ
  filter_upwards [he] with ω hω
  intro n t ht
  exact elementaryMartingaleProcess_eq_before_stop W V _ _ _ τ ω hω t ht

end OriginalLSVCoefficientValues
end
end LSV
