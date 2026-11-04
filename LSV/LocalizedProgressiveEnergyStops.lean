import LSV.LocalizedEnergyPrimitive

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Actual localization times constructed from a progressive integrand whose
energy is finite pathwise almost surely. No finite expected energy is required.
The null-set augmentation, regular energy and stopping times are all outputs. -/
theorem progressive_exists_energy_stopping_times
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hpath : ∀ᵐω∂μ,IntegrableOn (fun s=>(d.progressiveRealExtension hT.le U s ω)^2) (Ioc 0 d.T)) :
    ∃τ : ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ) (fun ω=>((τ n ω : Icc (0:ℝ) d.T):WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ω,Monotone (fun n=>τ n ω)) ∧
      (∀ω,∃N:ℕ,∀n≥N,(τ n ω).1=d.T) ∧
      (∀ᵐω∂μ,∀n,(∫s in Ioc 0 (τ n ω).1,(d.progressiveRealExtension hT.le U s ω)^2)≤(n+1:ℝ)) := by
  letI : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
  have hp : ∀ᵐω∂μ,Continuous (d.progressiveEnergy hT.le U · ω) ∧
      Monotone (d.progressiveEnergy hT.le U · ω) ∧ d.progressiveEnergy hT.le U ⊥ ω=0 := by
    filter_upwards [hpath] with ω hω
    have hc:=d.progressiveEnergy_continuous_monotone hT.le U ω hω
    refine ⟨hc.1,hc.2,?_⟩
    change (∫s in Ioc (0:ℝ) 0,(d.progressiveRealExtension hT.le U s ω)^2)=0
    simp
  obtain ⟨A,hAa,hAr,hAe⟩:=exists_regular_energy_version μ ℱ (d.progressiveEnergy hT.le U)
    (d.progressiveEnergy_adapted hT.le ℱ U hU) hp
  let τ:=fun (n : ℕ) ω=>energyLevelStop A (n+1:ℝ) ω
  refine ⟨τ,?_,?_,?_,?_⟩
  · intro n
    exact energyLevelStop_isStoppingTime _ A hAa (fun ω=>(hAr ω).1) (fun ω=>(hAr ω).2.1) _
  · intro ω m n hmn
    exact energyLevelStop_mono_level A ω (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · intro ω
    obtain ⟨N,hN⟩:=energyLevelStop_exhausts A (fun ω=>(hAr ω).2.1) ω
    refine ⟨N,fun n hn=>?_⟩
    change (energyLevelStop A (n+1:ℝ) ω).1=d.T
    rw [hN n hn]
    rfl
  · filter_upwards [hAe] with ω hω
    intro n
    change d.progressiveEnergy hT.le U (τ n ω) ω≤(n+1:ℝ)
    rw [←hω]
    exact energyLevelStop_value_le A (fun ω=>(hAr ω).1) _ ω (by rw [(hAr ω).2.2]; positivity)

end OriginalLSVCoefficientValues
end
end LSV
