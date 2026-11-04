import LSV.UniformGridItoIntegral
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Pullback of the actual Itô completion under a law-preserving adapted
map, with the same driving noise almost surely. Both integrand energies and
stochastic sums are transported, not merely the law of the candidate integral. -/
theorem IsUniformGridItoIntegral.pullback
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω')}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J)
    (hW : ∀ t,Measurable (W t))
    (X : Ω' → Ω) (hX : Measurable X) (hlaw : HasLaw X μ ν)
    (hpast : ∀ t,Measurable[𝒢 t,ℱ t] X)
    (V : Icc (0:ℝ) d.T → Ω' → ℝ)
    (hnoise : ∀ᵐ ω ∂ν,∀ t,W t (X ω)=V t ω) :
    d.IsUniformGridItoIntegral hT ν 𝒢 V
      (fun s ω => F s (X ω)) (fun t ω => J t (X ω)) := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  refine ⟨hJ.integrand_measurable.comp (measurable_fst.prodMk (hX.comp measurable_snd)),
    ?_,fun t => hlaw.memLp_comp (hJ.integral_memLp t),?_⟩
  · obtain ⟨E,hE⟩ := hJ.integrand_bounded
    exact ⟨E,fun s ω => hE s (X ω)⟩
  · refine ⟨fun n k ω => H n k (X ω),C,hC,
      fun n k => (hHa n k).comp_measurable (hpast _),
      fun n k ω => hHb n k (X ω),?_,?_⟩
    · have he (n : ℕ) :
          (∫ ω,(∫ s in Ioc 0 d.T,
            (d.uniformStepField n (fun k ω => H n k (X ω)) s ω-F s (X ω))^2) ∂ν)=
          (∫ z,(∫ s in Ioc 0 d.T,(d.uniformStepField n (H n) s z-F s z)^2) ∂μ) := by
        have hm := ((d.uniformStepField_measurable n (H n)
          (fun k => ((hHa n k).mono (ℱ.le _)).measurable)).sub
            hJ.integrand_measurable).pow_const 2
        exact hlaw.integral_comp hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      simpa only [he] using hHe
    · intro t
      have he (n : ℕ) :
          (∫ ω,(elementaryMartingaleProcess V (d.scalarNormalizationGrid hT n)
            (fun k ω => H n k (X ω)) (n+1) t ω-J t (X ω))^2 ∂ν)=
          (∫ z,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
            (H n) (n+1) t z-J t z)^2 ∂μ) := by
        have hm : Measurable (elementaryMartingaleProcess W
            (d.scalarNormalizationGrid hT n) (H n) (n+1) t) := by
          unfold elementaryMartingaleProcess elementaryMartingaleSegment
          apply Finset.measurable_sum
          intro k hk
          exact ((hHa n k).mono (ℱ.le _)).measurable.mul ((hW _).sub (hW _))
        calc
          _ = ∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
              (H n) (n+1) t (X ω)-J t (X ω))^2 ∂ν := by
            apply integral_congr_ae
            filter_upwards [hnoise] with ω hω
            simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,hω]
          _ = _ := hlaw.integral_comp
            ((hm.aestronglyMeasurable.sub (hJ.integral_memLp t).aestronglyMeasurable).pow 2)
      simpa only [he] using hHl t

end OriginalLSVCoefficientValues
end
end LSV
