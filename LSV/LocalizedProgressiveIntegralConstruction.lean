import LSV.LocalizedStoppedIntegrands

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Construct all energy-stopped stochastic integrals for a progressive
integrand with finite energy almost surely, without assuming integrability of
the original total energy. This constructs the localizing times and the
integrals; compatibility and gluing are separate assertions. -/
theorem progressive_exists_energy_localized_integrals
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hpath : ∀ᵐω∂μ,IntegrableOn (fun s=>(d.progressiveRealExtension hT.le U s ω)^2) (Ioc 0 d.T)) :
    ∃τ : ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
        (fun ω=>((τ n ω : Icc (0:ℝ) d.T):WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ω,Monotone (fun n=>τ n ω)) ∧
      (∀ω,∃N:ℕ,∀n≥N,(τ n ω).1=d.T) ∧
      ∃J : ℕ→Icc (0:ℝ) d.T→Ω→ℝ,
        ∀n,Martingale (J n) (relativeCompletedFiltration μ ℱ) μ ∧
          d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
            (d.progressiveRealExtension hT.le (stoppedIntegrand U (τ n))) (J n) := by
  letI : Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT.le⟩⟩
  obtain ⟨τ,hτ,hτmono,hτend,hE⟩:=d.progressive_exists_energy_stopping_times hT μ ℱ U hU hpath
  have hUc : IsStronglyProgressive (relativeCompletedFiltration μ ℱ) U := by
    intro t
    exact (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hWc:=martingale_relativeCompleted μ ℱ W hW
  have hQc:=martingale_relativeCompleted μ ℱ _ hQ
  have he (n : ℕ) : ∃J : Icc (0:ℝ) d.T→Ω→ℝ,
      Martingale J (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
        (d.progressiveRealExtension hT.le (stoppedIntegrand U (τ n))) J := by
    apply d.exists_finiteEnergyItoIntegral_of_progressive hT μ _ W hWc hQc hW2
      (stoppedIntegrand U (τ n)) (stoppedIntegrand_progressive _ U hUc (τ n) (hτ n))
    exact d.stoppedIntegrand_memLp_of_energy_bound hT.le μ _ U hUc (τ n) (hτ n) hpath
      (n+1:ℝ) (hE.mono (fun ω hω=>hω n))
  choose J hJ hJI using he
  exact ⟨τ,hτ,hτmono,hτend,J,fun n=>⟨hJ n,hJI n⟩⟩

end OriginalLSVCoefficientValues
end
end LSV
