import LSV.LocalizedPredictableDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Construction for an unbounded progressive integrand of finite time-law
energy. The bounded integrals used in the completion are themselves constructed
from delayed adapted averages; none is supplied as a premise. -/
theorem exists_finiteEnergyItoIntegral_of_progressive
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hE : MemLp (fun w : Ω×ℝ=>d.progressiveRealExtension hT.le U w.2 w.1)
      2 (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    ∃J : Icc (0:ℝ) d.T→Ω→ℝ,Martingale J ℱ μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le U) J := by
  have he (n : ℕ) : ∃Jn : Icc (0:ℝ) d.T→Ω→ℝ,Martingale Jn ℱ μ ∧
      d.IsUniformGridItoIntegral hT.le μ ℱ W
        (fun s ω=>clip (n+1:ℝ) (d.progressiveRealExtension hT.le U s ω)) Jn := by
    have hp : IsStronglyProgressive ℱ (fun t ω=>clip (n+1:ℝ) (U t ω)) :=
      fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hU t)
    exact d.exists_uniformGridItoIntegral_of_progressive hT μ ℱ W hW hQ hW2 _ hp
      (n+1:ℝ) (by positivity) (fun _ _=>clip_abs_le _ _ (by positivity))
  choose Jn hJM hJ using he
  exact d.exists_finiteEnergyItoIntegral_of_truncations hT μ ℱ W hW hQ hW2
    (d.progressiveRealExtension hT.le U) (d.progressiveRealExtension_measurable hT.le ℱ U hU)
    hE Jn hJ (fun n=>(hJM n).stronglyAdapted)

end OriginalLSVCoefficientValues
end
end LSV
