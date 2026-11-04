import LSV.LocalizedOptionalExpectation
import LSV.LocalizedContinuousIntegralConstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous stochastic integral vanishes at a stopping time whenever
its actual accumulated energy up to that stopping time vanishes. The optional
identity is proved from deterministic approximations, not assumed. -/
theorem IsFiniteEnergyItoIntegral.eq_zero_at_stop_of_energy_zero
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ}
    {J : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F (fun t ω=>J ω t))
    (hJm : Measurable J) (hJa : StronglyAdapted ℱ (fun t ω=>J ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (hz : ∀ᵐω∂μ,(∫s in Ioc 0 (τ ω).1,(F s ω)^2)=0) :
    ∀ᵐω∂μ,J ω (τ ω)=0 := by
  letI : Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT.le⟩⟩
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  let A:=fun (t:Icc (0:ℝ) d.T) ω=>∫s in Ioc 0 t.1,(F s ω)^2
  obtain ⟨hAa,hAM,hAc⟩:=hJ.actual_square_compensator (hT:=hT) hJa hW hQ hW2
  have hJM:=hJ.martingale (hT:=hT) hJa hW hW2
  have hmax:=continuous_martingale_square_maximal μ ℱ J hJm hJM hJ.integral_memLp tT
    (d.scalarNormalizationGrid hT.le) (fun n=>n+1) (d.scalarNormalizationGrid_monotone hT)
    (d.scalarNormalizationGrid_end hT) (d.scalarNormalizationGrid_approximates hT)
  have hAT : Integrable (A tT) μ:=hJ.integrand_memLp.integrable_sq.integral_prod_left
  have hc : ∀ᵐω∂μ,Continuous (fun t=>(J ω t)^2-A t ω) :=
    hAc.mono (fun ω hω=>(J ω).continuous.pow 2 |>.sub hω.1)
  have hb : ∀ᵐω∂μ,∀t,‖(J ω t)^2-A t ω‖≤‖J ω‖^2+A tT ω := by
    filter_upwards [hAc] with ω hω
    intro t
    have hm : A t ω≤A tT ω:=hω.2 t.2.2
    have hn : 0≤A t ω:=integral_nonneg (fun _=>sq_nonneg _)
    have hp:=pow_le_pow_left₀ (norm_nonneg _) ((J ω).norm_coe_le_norm t) 2
    have hh:=norm_sub_le ((J ω t)^2) (A t ω)
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (J ω t)),abs_of_nonneg hn,sq_abs] at hh hp
    exact hh.trans (add_le_add hp hm)
  have hτc : IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ ℱ t _ (hτ t)
  obtain ⟨hi,he⟩:=d.ae_continuous_martingale_optional_expectation hT μ _ _ hAM hc
    (fun ω=>‖J ω‖^2+A tT ω) (hmax.1.add hAT) hb τ hτc
  have ht0 : (∫ω,(J ω tT)^2-A tT ω ∂μ)=0 := by
    rw [integral_sub (hJ.integral_memLp tT).integrable_sq hAT,
      hJ.isometry (hT:=hT) hW hQ hW2 tT]
    exact sub_self _
  have hsame : (fun ω=>(J ω (τ ω))^2-A (τ ω) ω)=ᵐ[μ](fun ω=>(J ω (τ ω))^2) := by
    filter_upwards [hz] with ω hω
    change (J ω (τ ω))^2-(∫s in Ioc 0 (τ ω).1,(F s ω)^2)=(J ω (τ ω))^2
    rw [hω,sub_zero]
  have hsq : (∫ω,(J ω (τ ω))^2 ∂μ)=0:=
    (integral_congr_ae hsame).symm.trans (he.trans ht0)
  have hzsq := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω=>sq_nonneg _))
    (hi.congr hsame)).mp hsq
  exact hzsq.mono (fun ω hω=>sq_eq_zero_iff.mp hω)

/-- Vanishing holds simultaneously at every time before the stop, by a
single countable dense set and the already constructed continuous paths. -/
theorem IsFiniteEnergyItoIntegral.eq_zero_before_stop_of_energy_zero
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ}
    {J : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F (fun t ω=>J ω t))
    (hJm : Measurable J) (hJa : StronglyAdapted ℱ (fun t ω=>J ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (hz : ∀ᵐω∂μ,(∫s in Ioc 0 (τ ω).1,(F s ω)^2)=0) :
    ∀ᵐω∂μ,∀t≤τ ω,J ω t=0 := by
  have he (t : Icc (0:ℝ) d.T) : ∀ᵐω∂μ,J ω (min (τ ω) t)=0 := by
    have hs : IsStoppingTime ℱ (fun ω=>((min (τ ω) t):WithTop (Icc (0:ℝ) d.T))) := by
      simpa only [WithTop.coe_min] using hτ.min_const t
    apply hJ.eq_zero_at_stop_of_energy_zero (hT:=hT) hJm hJa hW hQ hW2 _ hs
    filter_upwards [hz,timeLaw_energy_primitive_continuous_monotone μ d.T hT.le F hJ.integrand_memLp] with ω hω hm
    exact le_antisymm ((hm.2 (min_le_left _ _)).trans_eq hω)
      (integral_nonneg (fun _=>sq_nonneg _))
  obtain ⟨S,hSc,hSd⟩:=TopologicalSpace.exists_countable_dense (Icc (0:ℝ) d.T)
  letI : Countable S:=hSc.to_subtype
  have hcommon : ∀ᵐω∂μ,∀t:S,J ω (min (τ ω) t.1)=0:=ae_all_iff.mpr (fun t=>he t.1)
  filter_upwards [hcommon] with ω hω
  have heq : EqOn (fun t=>J ω (min (τ ω) t)) (fun _=>0) S:=fun t ht=>hω ⟨t,ht⟩
  have hall:=heq.closure ((J ω).continuous.comp (continuous_const.min continuous_id)) continuous_const
  intro t ht
  simpa only [min_eq_right ht] using hall (hSd t)

end OriginalLSVCoefficientValues
end
end LSV
