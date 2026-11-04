import LSV.LocalizedMartingaleFrozenEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem stoppedIntegrand_energy_prefix
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ) (τ : Ω→Icc (0:ℝ) d.T)
    (t : Icc (0:ℝ) d.T) (ω : Ω) :
    (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT (stoppedIntegrand U τ) s ω)^2)=
      ∫s in Ioc 0 (min t (τ ω)).1,(d.progressiveRealExtension hT U s ω)^2 := by
  classical
  have he : (fun s=>(d.progressiveRealExtension hT (stoppedIntegrand U τ) s ω)^2)=ᵐ[volume.restrict (Ioc 0 t.1)]
      (Iic (τ ω).1).indicator (fun s=>(d.progressiveRealExtension hT U s ω)^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hc : (scalarTimeClamp d.T hT s).1=s:=scalarTimeClamp_value d.T hT s ⟨hs.1.le,hs.2.trans t.2.2⟩
    have hh : scalarTimeClamp d.T hT s≤τ ω ↔ s≤(τ ω).1:=by
      change (scalarTimeClamp d.T hT s).1≤(τ ω).1 ↔ _
      rw [hc]
    simp only [progressiveRealExtension,stoppedIntegrand,hh,Set.indicator_apply,Set.mem_Iic]
    split_ifs <;> simp
  rw [integral_congr_ae he,setIntegral_indicator measurableSet_Iic]
  have hset : Ioc 0 t.1∩Iic (τ ω).1=Ioc 0 (min t (τ ω)).1 := by
    ext s
    change ((0<s ∧ s≤t.1) ∧ s≤(τ ω).1) ↔ (0<s ∧ s≤min t.1 (τ ω).1)
    rw [le_min_iff]
    tauto
  rw [hset]

/-- The integral of the stopped field really stays constant after its stop. -/
theorem IsFiniteEnergyItoIntegral.stopped_field_constant_after
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {U : Icc (0:ℝ) d.T→Ω→ℝ}
    {J : Ω→C(Icc (0:ℝ) d.T,ℝ)} (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (stoppedIntegrand U τ)) (fun t ω=>J ω t))
    (hJa : StronglyAdapted ℱ (fun t ω=>J ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    ∀ᵐω∂μ,∀t,τ ω≤t→J ω t=J ω (τ ω) := by
  obtain ⟨hAa,hAM,hAc⟩:=hJ.actual_square_compensator (hT:=hT) hJa hW hQ hW2
  apply d.continuous_martingale_constant_after_stop hT μ (relativeCompletedFiltration μ ℱ)
    (fun t ω=>J ω t) _ (martingale_relativeCompleted μ ℱ _ (hJ.martingale (hT:=hT) hJa hW hW2))
    hAM hJ.integral_memLp (fun ω=>(J ω).continuous) τ
    (fun t=>le_relativeCompletedFiltration μ ℱ t _ (hτ t))
  apply ae_of_all
  intro ω s t hτs hst
  rw [d.stoppedIntegrand_energy_prefix hT.le U τ t ω,
    d.stoppedIntegrand_energy_prefix hT.le U τ s ω,
    min_eq_right (hτs.trans hst),min_eq_right hτs]

/-- Stopping commutes with the constructed continuous stochastic integral.
Both integral predicates refer to actual L2 limits of elementary sums; their
identification at the stopping time is proved, not encoded in the predicates. -/
theorem IsFiniteEnergyItoIntegral.stopping_identity
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {U : Icc (0:ℝ) d.T→Ω→ℝ}
    {J K : Ω→C(Icc (0:ℝ) d.T,ℝ)} (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) (fun t ω=>J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (stoppedIntegrand U τ)) (fun t ω=>K ω t))
    (hJm : Measurable J) (hKm : Measurable K)
    (hJa : StronglyAdapted ℱ (fun t ω=>J ω t)) (hKa : StronglyAdapted ℱ (fun t ω=>K ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    ∀ᵐω∂μ,∀t,K ω t=J ω (min t (τ ω)) := by
  have hbefore:=hJ.eq_before_stop (hT:=hT) hK hJm hKm hJa hKa hW hQ hW2 τ hτ
    (ae_of_all _ (fun ω=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hc : (scalarTimeClamp d.T hT.le s).1=s:=scalarTimeClamp_value d.T hT.le s
        ⟨hs.1.le,hs.2.trans (τ ω).2.2⟩
      have ht : scalarTimeClamp d.T hT.le s≤τ ω:=by
        change (scalarTimeClamp d.T hT.le s).1≤_; rw [hc]; exact hs.2
      simp only [progressiveRealExtension,stoppedIntegrand,ite_eq_left ht]))
  have hafter:=hK.stopped_field_constant_after (hT:=hT) τ hτ hKa hW hQ hW2
  filter_upwards [hbefore,hafter] with ω hb ha
  intro t
  by_cases ht : t≤τ ω
  · rw [min_eq_left ht]; exact (hb t ht).symm
  · rw [min_eq_right (le_of_not_ge ht),ha t (le_of_not_ge ht)]
    exact (hb (τ ω) le_rfl).symm

end OriginalLSVCoefficientValues
end
end LSV
