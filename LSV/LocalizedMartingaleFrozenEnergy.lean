import LSV.LocalizedItoCompatibility

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- On a past-measurable event where the quadratic compensator does not
increase, the martingale increment vanishes. -/
theorem martingale_increment_zero_on_event_of_energy_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι→Ω→ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀t,MemLp (M t) 2 μ) (s t : ι) (hst : s≤t)
    (E : Set Ω) (hE : MeasurableSet[ℱ s] E)
    (hAe : ∀ᵐω∂μ,ω∈E→A t ω=A s ω) :
    ∀ᵐω∂μ,ω∈E→M t ω=M s ω := by
  have hAi (u : ι) : Integrable (A u) μ := by
    convert (hM2 u).integrable_sq.sub (hQ.integrable u) using 1
    funext ω; change A u ω=(M u ω)^2-((M u ω)^2-A u ω); ring
  have hV : Integrable (fun ω=>(M t ω-M s ω)^2-(A t ω-A s ω)) μ:=
    ((hM2 t).sub (hM2 s)).integrable_sq.sub ((hAi t).sub (hAi s))
  have hz:=martingale_quadratic_increment_condExp_zero μ ℱ M A hM hQ hM2 s t hst
  have hi0 : (∫ω in E,(M t ω-M s ω)^2-(A t ω-A s ω) ∂μ)=0 := by
    rw [← setIntegral_condExp (ℱ.le s) hV hE]
    exact (integral_congr_ae (ae_restrict_of_ae hz)).trans (integral_zero _ _)
  have hsquare : (∫ω in E,(M t ω-M s ω)^2 ∂μ)=0 := by
    apply (integral_congr_ae ?_).trans hi0
    filter_upwards [ae_restrict_of_ae hAe,ae_restrict_mem (ℱ.le s _ hE)] with ω he hmem
    rw [he hmem,sub_self,sub_zero]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω=>sq_nonneg _))
    (((hM2 t).sub (hM2 s)).integrable_sq.integrableOn)).mp hsquare
  change ∀ᵐω∂μ.restrict E,(M t ω-M s ω)^2=0 at hzero
  rw [ae_restrict_iff' (ℱ.le s _ hE)] at hzero
  exact hzero.mono (fun ω hω hmem=>sub_eq_zero.mp (sq_eq_zero_iff.mp (hω hmem)))

namespace OriginalLSVCoefficientValues

/-- A continuous martingale is constant after a stopping time if its actual
quadratic compensator is constant there. A common countable collection of
grid values yields one exceptional set for all times. -/
theorem continuous_martingale_constant_after_stop
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0:ℝ) d.T→Ω→ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀t,MemLp (M t) 2 μ) (hc : ∀ω,Continuous (M · ω))
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (hAe : ∀ᵐω∂μ,∀s t,τ ω≤s→s≤t→A t ω=A s ω) :
    ∀ᵐω∂μ,∀t,τ ω≤t→M t ω=M (τ ω) ω := by
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  have he (n k : ℕ) : ∀ᵐω∂μ,τ ω≤d.scalarNormalizationGrid hT.le n k→
      M tT ω=M (d.scalarNormalizationGrid hT.le n k) ω := by
    apply martingale_increment_zero_on_event_of_energy_eq μ ℱ M A hM hQ hM2 _ tT
      (d.scalarNormalizationGrid hT.le n k).2.2 {ω | τ ω≤d.scalarNormalizationGrid hT.le n k}
    · simpa only [WithTop.coe_le_coe] using hτ (d.scalarNormalizationGrid hT.le n k)
    · exact hAe.mono (fun ω hω hmem=>hω _ _ hmem (d.scalarNormalizationGrid hT.le n k).2.2)
  have hcommon : ∀ᵐω∂μ,∀n k,τ ω≤d.scalarNormalizationGrid hT.le n k→
      M tT ω=M (d.scalarNormalizationGrid hT.le n k) ω :=
    ae_all_iff.mpr (fun n=>ae_all_iff.mpr (he n))
  filter_upwards [hcommon] with ω hω
  have hall (t : Icc (0:ℝ) d.T) (ht : τ ω≤t) : M t ω=M tT ω := by
    have heq (n : ℕ) : M (d.stoppingGridUpper hT (fun _ : Unit=>t) n ()) ω=M tT ω :=
      (hω n (d.stoppingGridIndex hT (fun _ : Unit=>t) n ())
        (ht.trans (d.stoppingGridUpper_ge hT (fun _ : Unit=>t) n ()))).symm
    have hl : Tendsto (fun n=>M (d.stoppingGridUpper hT (fun _ : Unit=>t) n ()) ω) atTop (𝓝 (M t ω)) :=
      (hc ω).continuousAt.tendsto.comp (d.stoppingGridUpper_tendsto hT (fun _ : Unit=>t) ())
    exact tendsto_nhds_unique hl (by simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>M tT ω) atTop (𝓝 (M tT ω))))
  exact fun t ht=>(hall t ht).trans (hall (τ ω) le_rfl).symm

end OriginalLSVCoefficientValues
end
end LSV
