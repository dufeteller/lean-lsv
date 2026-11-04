import LSV.LocalizedFiniteBracketIsometry
import LSV.LocalizedIntegralInitialValue

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The unit integrand gives the original zero-started driver itself. The
claim follows by telescoping the actual finite stochastic sums. -/
theorem unitField_isUniformGridBracketDensityIntegral
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (θ:ℝ→Ω→ℝ)
    (hM2:∀t,MemLp (M t) 2 μ) (h0:M ⊥=ᵐ[μ]0) :
    d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ M θ (fun _ _=>1) M := by
  refine ⟨measurable_const,⟨1,fun _ _=>by norm_num⟩,hM2,
    (fun _ _ _=>1),(fun _=>1),(fun _=>by norm_num),
    (fun _ _=>stronglyMeasurable_const),(fun _ _ _=>by norm_num),?_,?_⟩
  · simpa only [uniformStepField,sub_self,zero_pow (by decide:2≠0),zero_mul,integral_zero] using
      (tendsto_const_nhds:Tendsto (fun _n:ℕ=>(0:ℝ)) atTop (𝓝 0))
  · intro t
    have he (n): (fun ω=>elementaryMartingaleProcess M (d.scalarNormalizationGrid hT.le n)
        (fun _ _=>1) (n+1) t ω)=ᵐ[μ]M t := by
      filter_upwards [h0] with ω hω
      simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,one_mul]
      rw [Finset.sum_range_sub (fun k=>M (min t (d.scalarNormalizationGrid hT.le n k)) ω) (n+1),
        d.scalarNormalizationGrid_end hT]
      have hz:d.scalarNormalizationGrid hT.le n 0=(⊥:Icc (0:ℝ) d.T) := by
        apply Subtype.ext
        rw [d.scalarNormalizationGrid_value hT n 0 (by omega)]
        simp
      rw [hz,min_eq_left (show t≤⟨d.T,hT.le,le_rfl⟩ from t.2.2),min_eq_right bot_le,hω]
      simp
    have hz (n):(∫ω,(elementaryMartingaleProcess M (d.scalarNormalizationGrid hT.le n)
        (fun _ _=>1) (n+1) t ω-M t ω)^2 ∂μ)=0 := by
      have hh:(fun ω=>(elementaryMartingaleProcess M (d.scalarNormalizationGrid hT.le n)
          (fun _ _=>1) (n+1) t ω-M t ω)^2)=ᵐ[μ](fun _=>0) :=
        (he n).mono (fun ω hω=>by dsimp only at hω ⊢;rw [hω];ring)
      simpa only [integral_zero] using integral_congr_ae hh
    simpa only [hz] using (tendsto_const_nhds:Tendsto (fun _n:ℕ=>(0:ℝ)) atTop (𝓝 0))

/-- The same unit-field identity belongs to the unbounded finite-energy
completion, with no approximation premise remaining. -/
theorem unitField_isFiniteBracketEnergyIntegral
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (θ:ℝ→Ω→ℝ)
    (hMa:StronglyAdapted ℱ M) (hM2:∀t,MemLp (M t) 2 μ) (h0:M ⊥=ᵐ[μ]0)
    (hθi:Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ M θ (fun _ _=>1) M :=
  (d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ M θ hM2 h0).toFinite hMa hθi

end OriginalLSVCoefficientValues

/-- Equality of square and mixed compensators identifies two continuous
martingales. The zero square of their difference is derived by polarization. -/
theorem martingales_eq_of_common_compensator {Ω ι:Type*} [MeasurableSpace Ω]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω)) (M N A:ι→Ω→ℝ)
    (hM:Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hN:Martingale (fun t ω=>(N t ω)^2-A t ω) ℱ μ)
    (hC:Martingale (fun t ω=>M t ω*N t ω-A t ω) ℱ μ)
    (h0:M ⊥=ᵐ[μ]N ⊥)
    (hcM:∀ᵐω∂μ,Continuous (M · ω)) (hcN:∀ᵐω∂μ,Continuous (N · ω)) :
    ∀ᵐω∂μ,∀t,M t ω=N t ω := by
  have hQ:Martingale (fun t ω=>(M t ω-N t ω)^2) ℱ μ := by
    convert (hM.add hN).sub (hC.smul 2) using 1
    funext t ω;dsimp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  have he (t):M t=ᵐ[μ]N t := by
    have hh:=integral_congr_ae (hQ.condExp_ae_eq (show (⊥:ι)≤t from bot_le))
    rw [integral_condExp (ℱ.le ⊥)] at hh
    have hi:(∫ω,(M ⊥ ω-N ⊥ ω)^2 ∂μ)=0 := by
      have hi:=integral_congr_ae (h0.mono (fun ω h=>show (M ⊥ ω-N ⊥ ω)^2=(0:ℝ) by rw [h];ring))
      simpa only [integral_zero] using hi
    rw [hi] at hh
    have hz: (fun ω=>(M t ω-N t ω)^2)=ᵐ[μ]0:=
      (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) (hQ.integrable t)).mp hh
    exact hz.mono (fun _ h=>sub_eq_zero.mp (sq_eq_zero_iff.mp h))
  obtain ⟨S,hSc,hSd⟩:=TopologicalSpace.exists_countable_dense ι
  letI:Countable S:=hSc.to_subtype
  have hh:∀ᵐω∂μ,∀t:S,M t.1 ω=N t.1 ω:=ae_all_iff.mpr (fun t=>he t.1)
  filter_upwards [hh,hcM,hcN] with ω hω hm hn
  have heq:EqOn (M · ω) (N · ω) S:=fun t ht=>hω ⟨t,ht⟩
  exact fun t=>heq.closure hm hn (hSd t)

end
end LSV
