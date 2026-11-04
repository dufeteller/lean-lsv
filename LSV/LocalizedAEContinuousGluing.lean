import LSV.LocalizedContinuousGluing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Continuous compatible paths that almost surely eventually agree on the entire compact
time interval glue to one adapted continuous version. The limit is built by
`limUnder`; no convergence or gluing object is assumed. -/
theorem exists_continuous_gluing_of_ae_exhausting_stops
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℝ) (hT : 0≤T)
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (J : ℕ→Ω→C(Icc (0:ℝ) T,ℝ)) (hJa : ∀n,StronglyAdapted ℱ (fun t ω=>J n ω t))
    (τ : ℕ→Ω→Icc (0:ℝ) T)
    (hend : ∀ᵐω∂μ,∃N:ℕ,∀n≥N,(τ n ω).1=T)
    (hcompat : ∀ᵐω∂μ,∀n m,n≤m→∀t≤τ n ω,J n ω t=J m ω t) :
    ∃B : Ω→C(Icc (0:ℝ) T,ℝ),Measurable B ∧
      StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
      (∀ᵐω∂μ,∀n t,t≤τ n ω→B ω t=J n ω t) := by
  let I:=fun t ω=>limUnder atTop (fun n=>J n ω t)
  have hIa : StronglyAdapted ℱ I := by
    intro t
    letI : MeasurableSpace Ω:=ℱ t
    exact StronglyMeasurable.limUnder (fun n=>hJa n t)
  have hIp : ∀ᵐω∂μ,Continuous (I · ω) ∧ ∀n t,t≤τ n ω→I t ω=J n ω t := by
    filter_upwards [hcompat,hend] with ω hω hendω
    obtain ⟨N,hN⟩:=hendω
    have hNt (t:Icc (0:ℝ) T) : t≤τ N ω := by
      change t.1≤(τ N ω).1
      rw [hN N le_rfl]; exact t.2.2
    have he (t:Icc (0:ℝ) T) : I t ω=J N ω t := by
      apply Filter.Tendsto.limUnder_eq
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hω N n hn t (hNt t)
    constructor
    · have hf : (I · ω)=(fun t=>J N ω t):=funext he
      rw [hf]; exact (J N ω).continuous
    · intro n t ht
      rw [he t]
      have hn:=hω n (max n N) (le_max_left _ _) t ht
      have hnn:=hω N (max n N) (le_max_right _ _) t (hNt t)
      exact hnn.trans hn.symm
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ T I
    (fun t=>((hIa t).mono (ℱ.le t)).measurable) (hIp.mono (fun _ h=>h.1))
  refine ⟨B,hBm,?_,?_⟩
  · apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _ (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
    intro t
    exact (hIa t).aestronglyMeasurable.congr (hBe.mono (fun ω hω=>(hω t).symm))
  · filter_upwards [hIp,hBe] with ω hω he
    exact fun n t ht=>(he t).trans (hω.2 n t ht)

end
end LSV
