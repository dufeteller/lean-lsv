import LSV.LocalizedUnitClockRemoval

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- All localizers can be removed for the normalized pair. This establishes
true martingale identities for the two coordinates, their unit clocks and
their original correlation integral. Gaussianity is not assumed or claimed. -/
theorem NormalizedLocalPairOnStops.true_martingales
    {d:OriginalLSVCoefficientValues} {hT:0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    {L R:d.PositiveLocalBracketDriver hT μ ℱ} {ρ:Icc (0:ℝ) d.T→Ω→ℝ}
    {σ:ℕ→Ω→Icc (0:ℝ) d.T} {W B:Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (h:d.NormalizedLocalPairOnStops hT μ ℱ L R ρ σ W B)
    (hρ:IsStronglyProgressive ℱ ρ) (hρb:∀t ω,|ρ t ω|≤1)
    (hσ:∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hm:∀ᵐω∂μ,Monotone (σ · ω))
    (he:∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) :
    let 𝒢:=relativeCompletedFiltration μ ℱ
    Martingale (fun t ω=>W ω t) 𝒢 μ ∧ Martingale (fun t ω=>B ω t) 𝒢 μ ∧
    (∀t,MemLp (fun ω=>W ω t) 2 μ) ∧ (∀t,MemLp (fun ω=>B ω t) 2 μ) ∧
    Martingale (fun t ω=>(W ω t)^2-t.1) 𝒢 μ ∧
    Martingale (fun t ω=>(B ω t)^2-t.1) 𝒢 μ ∧
    Martingale (fun t ω=>W ω t*B ω t-
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω) 𝒢 μ := by
  let 𝒢:=relativeCompletedFiltration μ ℱ
  have hcomplete:relativeCompletedFiltration μ 𝒢=𝒢:=relativeCompletedFiltration_idempotent μ ℱ
  obtain ⟨hWM,hW2,hWQ,hWL⟩:=d.unit_clock_remove_localizers hT μ 𝒢 (fun t ω=>W ω t)
    h.left_integral.integral_adapted (fun ω=>(W ω).continuous) h.left_integral.initial_zero
    σ hσ hm he h.left_integral.integral_martingale
    (fun n=>(h.left_integral.integral_property n).integral_memLp) h.left_clock
  obtain ⟨hBM,hB2,hBQ,hBL⟩:=d.unit_clock_remove_localizers hT μ 𝒢 (fun t ω=>B ω t)
    h.right_integral.integral_adapted (fun ω=>(B ω).continuous) h.right_integral.initial_zero
    σ hσ hm he h.right_integral.integral_martingale
    (fun n=>(h.right_integral.integral_property n).integral_memLp) h.right_clock
  refine ⟨hWM,hBM,hW2,hB2,hWQ,hBQ,?_⟩
  let C:=d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ)
  let Cn:=fun n t ω=>C (min t (σ n ω)) ω
  have hρm:=d.progressiveRealExtension_measurable hT.le ℱ ρ hρ
  have hCm (t:Icc (0:ℝ) d.T):Measurable (C t):=
    (hρm.stronglyMeasurable.integral_prod_left').measurable
  have hCb (t:Icc (0:ℝ) d.T) (ω:Ω):|C t ω|≤d.T := by
    have hh:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Ioc (0:ℝ) t.1)
      (f:=fun s=>d.progressiveRealExtension hT.le ρ s ω)
      (by simp [Real.volume_Ioc]) (C:=1) (fun s _=>by
        rw [Real.norm_eq_abs];exact hρb _ _)
    have hh':|C t ω|≤t.1:=by simpa [C,bracketDensityPrimitive,t.2.1] using hh
    exact hh'.trans t.2.2
  have hCi (t:Icc (0:ℝ) d.T):Integrable (C t) μ:=
    (integrable_const d.T).mono' (hCm t).aestronglyMeasurable
      (ae_of_all _ (fun ω=>by rw [Real.norm_eq_abs];exact hCb t ω))
  have hCni (n:ℕ) (t:Icc (0:ℝ) d.T):Integrable (Cn n t) μ := by
    convert (((h.left_integral.integral_property n).integral_memLp t).integrable_mul
      ((h.right_integral.integral_property n).integral_memLp t)).sub ((h.correlation n).integrable t) using 1
    funext ω;dsimp only [Cn,C,Pi.sub_apply,Pi.mul_apply];ring
  have hCL (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,|Cn n t ω-C t ω| ∂μ) atTop (𝓝 0) := by
    have hh:=tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun n ω=>|Cn n t ω-C t ω|) (f:=fun _=>(0:ℝ)) (fun _=>2*d.T)
      (fun n=>((hCni n t).sub (hCi t)).abs.aestronglyMeasurable) (integrable_const _)
      (fun n=>ae_of_all _ (fun ω=>by
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hCb _ _) (hCb _ _)) |>.trans_eq (by ring)))
      (he.mono (fun ω hω=>by
        obtain ⟨N,hN⟩:=hω
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        have hs:σ n ω=(⊤:Icc (0:ℝ) d.T):=Subtype.ext (hN n hn)
        simp only [Cn,hs,min_eq_left le_top,sub_self,abs_zero]))
    simpa only [integral_zero] using hh
  obtain ⟨A,hAa,-,hAe,hAQ⟩:=exists_cross_compensator_of_L2_L1_limit μ 𝒢
    (fun n t ω=>W ω (min t (σ n ω))) (fun n t ω=>B ω (min t (σ n ω))) Cn
    (fun n=>(h.left_integral.integral_property n).integral_memLp)
    (fun n=>(h.right_integral.integral_property n).integral_memLp) hCni h.correlation
    (fun t ω=>W ω t) (fun t ω=>B ω t) C hWM.stronglyAdapted hBM.stronglyAdapted
    hW2 hB2 hCi hWL hBL hCL
  have hCa:StronglyAdapted 𝒢 C := by
    have hh:=stronglyAdapted_relativeCompleted_of_ae μ 𝒢 C hCm
      (fun t=>(hAa t).aestronglyMeasurable.congr (hAe t))
    rwa [hcomplete] at hh
  apply hAQ.congr (fun t=>(hWM.stronglyAdapted t).mul (hBM.stronglyAdapted t) |>.sub (hCa t))
  intro t
  exact (hAe t).mono (fun _ h=>by dsimp only [Pi.sub_apply,Pi.mul_apply] at h ⊢;rw [h])

end OriginalLSVCoefficientValues
end
end LSV
