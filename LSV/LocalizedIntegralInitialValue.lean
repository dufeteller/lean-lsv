import LSV.LocalizedBracketPieceGluing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

theorem L2_limit_of_ae_zero_is_zero {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) (X:ℕ→Ω→ℝ) (J:Ω→ℝ) (hJ:MemLp J 2 μ)
    (hX:∀n,X n=ᵐ[μ]0)
    (hl:Tendsto (fun n=>∫ω,(X n ω-J ω)^2 ∂μ) atTop (𝓝 0)) : J=ᵐ[μ]0 := by
  have he (n:ℕ):(∫ω,(X n ω-J ω)^2 ∂μ)=∫ω,(J ω)^2 ∂μ := by
    apply integral_congr_ae
    exact (hX n).mono (fun _ h=>by simpa only [h,Pi.zero_apply,zero_sub,neg_sq])
  simp only [he] at hl
  have hz:(∫ω,(J ω)^2 ∂μ)=0:=tendsto_nhds_unique tendsto_const_nhds hl
  have hh:=(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _=>sq_nonneg _)) hJ.integrable_sq).mp hz
  exact hh.mono (fun _ h=>by simpa only [Pi.zero_apply,sq_eq_zero_iff] using h)

namespace OriginalLSVCoefficientValues

theorem IsUniformGridBracketDensityItoIntegral.initial_zero
    {d:OriginalLSVCoefficientValues} {hT:0≤d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    {M J:Icc (0:ℝ) d.T→Ω→ℝ} {θ F:ℝ→Ω→ℝ}
    (hJ:d.IsUniformGridBracketDensityItoIntegral hT μ ℱ M θ F J) : J ⊥=ᵐ[μ]0 := by
  obtain ⟨H,-,-,-,-,-,hl⟩:=hJ.approximation
  apply L2_limit_of_ae_zero_is_zero μ
    (fun n=>elementaryMartingaleProcess M (d.scalarNormalizationGrid hT n) (H n) (n+1) ⊥)
    (J ⊥) (hJ.integral_memLp ⊥) _ (hl ⊥)
  intro n
  apply ae_of_all
  intro ω
  simp [elementaryMartingaleProcess,elementaryMartingaleSegment]

theorem IsFiniteBracketEnergyItoIntegral.initial_zero
    {d:OriginalLSVCoefficientValues} {hT:0≤d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    {M J:Icc (0:ℝ) d.T→Ω→ℝ} {θ F:ℝ→Ω→ℝ}
    (hJ:d.IsFiniteBracketEnergyItoIntegral hT μ ℱ M θ F J) : J ⊥=ᵐ[μ]0 := by
  obtain ⟨Fn,Jn,hJn,-,-,hl⟩:=hJ.approximation
  exact L2_limit_of_ae_zero_is_zero μ (fun n=>Jn n ⊥) (J ⊥) (hJ.integral_memLp ⊥)
    (fun n=>(hJn n).initial_zero) (hl ⊥)

theorem LocalBracketIntegralOnStops.initial_zero
    {d:OriginalLSVCoefficientValues} {hT:0≤d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    {M:Icc (0:ℝ) d.T→Ω→ℝ} {θ F:ℝ→Ω→ℝ}
    {σ:ℕ→Ω→Icc (0:ℝ) d.T} {J:Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hJ:d.LocalBracketIntegralOnStops hT μ ℱ M F θ σ J) :
    (fun ω=>J ω ⊥)=ᵐ[μ]0 := by
  simpa only [min_eq_left bot_le] using (hJ.integral_property 0).initial_zero

end OriginalLSVCoefficientValues
end
end LSV
