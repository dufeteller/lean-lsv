import LSV.LocalizedProgressiveLocalIntegral
import LSV.FiniteHorizonBrownianMartingales

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The glued local integral starts at zero and has the actual energy
integral as a local square compensator. This assertion is about the same
constructed paths and the same localizing sequence, not an independently
chosen quadratic-variation process. -/
theorem progressive_exists_local_integral_with_actual_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (hWc : ∀ᵐω∂μ,Continuous (W · ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hpath : ∀ᵐω∂μ,IntegrableOn (fun s=>(d.progressiveRealExtension hT.le U s ω)^2) (Ioc 0 d.T)) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
      (∀ᵐω∂μ,B ω ⟨0,le_rfl,hT.le⟩=0) ∧
      ∃τ : ℕ→Ω→Icc (0:ℝ) d.T,
        (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
          (fun ω=>(τ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
        (∀ω,Monotone (τ · ω)) ∧ (∀ω,∃N:ℕ,∀n≥N,(τ n ω).1=d.T) ∧
        ∀n,Martingale (fun t ω=>B ω (min t (τ n ω))) (relativeCompletedFiltration μ ℱ) μ ∧
          Martingale (fun t ω=>(B ω (min t (τ n ω)))^2-
            ∫s in Ioc 0 (min t (τ n ω)).1,(d.progressiveRealExtension hT.le U s ω)^2)
            (relativeCompletedFiltration μ ℱ) μ ∧
          d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
            (d.progressiveRealExtension hT.le (stoppedIntegrand U (τ n)))
            (fun t ω=>B ω (min t (τ n ω))) := by
  obtain ⟨B,hBm,hBa,τ,hτ,hmono,hend,hBI⟩:=d.progressive_exists_local_integral_ae_continuous_driver
    hT μ ℱ W hW hQ hW2 hWc U hU hpath
  have hWm:=martingale_relativeCompleted μ ℱ W hW
  have hQm:=martingale_relativeCompleted μ ℱ _ hQ
  let t0:Icc (0:ℝ) d.T:=⟨0,le_rfl,hT.le⟩
  have h0min (ω : Ω) : min t0 (τ 0 ω)=t0:=min_eq_left (τ 0 ω).2.1
  have hzero : ∀ᵐω∂μ,B ω t0=0 := by
    have hh:=(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω=>sq_nonneg _))
      ((hBI 0).2.integral_memLp t0).integrable_sq).mp
      ((hBI 0).2.isometry (hT:=hT) hWm hQm hW2 t0 |>.trans (by simp [t0]))
    exact hh.mono (fun ω hω=>by simpa only [h0min,Pi.zero_apply,sq_eq_zero_iff] using hω)
  refine ⟨B,hBm,hBa,hzero,τ,hτ,hmono,hend,?_⟩
  intro n
  obtain ⟨ha,hq,hc⟩:=(hBI n).2.actual_square_compensator (hT:=hT)
    (hBI n).1.stronglyAdapted hWm hQm hW2
  rw [relativeCompletedFiltration_idempotent] at hq
  refine ⟨(hBI n).1,?_,(hBI n).2⟩
  convert hq using 1
  funext t ω
  rw [d.stoppedIntegrand_energy_prefix hT.le U (τ n) t ω]

/-- In particular all hypotheses on the driver are provided by an actual
finite-horizon Brownian motion, including its square-integrability. -/
theorem brownian_progressive_exists_local_integral_with_actual_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hpath : ∀ᵐω∂μ,IntegrableOn (fun s=>(d.progressiveRealExtension hT.le U s ω)^2) (Ioc 0 d.T)) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
      (∀ᵐω∂μ,B ω ⟨0,le_rfl,hT.le⟩=0) ∧
      ∃τ : ℕ→Ω→Icc (0:ℝ) d.T,
        (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
          (fun ω=>(τ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
        (∀ω,Monotone (τ · ω)) ∧ (∀ω,∃N:ℕ,∀n≥N,(τ n ω).1=d.T) ∧
        ∀n,Martingale (fun t ω=>B ω (min t (τ n ω))) (relativeCompletedFiltration μ ℱ) μ ∧
          Martingale (fun t ω=>(B ω (min t (τ n ω)))^2-
            ∫s in Ioc 0 (min t (τ n ω)).1,(d.progressiveRealExtension hT.le U s ω)^2)
            (relativeCompletedFiltration μ ℱ) μ ∧
          d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
            (d.progressiveRealExtension hT.le (stoppedIntegrand U (τ n)))
            (fun t ω=>B ω (min t (τ n ω))) :=
  d.progressive_exists_local_integral_with_actual_energy hT μ ℱ W hW.martingale hW.square_martingale
    hW.memLp_two hW.continuous_ae U hU hpath

end OriginalLSVCoefficientValues
end
end LSV
