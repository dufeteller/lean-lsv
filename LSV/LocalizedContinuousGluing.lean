import LSV.LocalizedItoStoppingIdentity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Continuous compatible paths that eventually agree on the entire compact
time interval glue to one adapted continuous version. The limit is built by
`limUnder`; no convergence or gluing object is assumed. -/
theorem exists_continuous_gluing_of_compatible_stops
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℝ) (hT : 0≤T)
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (J : ℕ→Ω→C(Icc (0:ℝ) T,ℝ)) (hJa : ∀n,StronglyAdapted ℱ (fun t ω=>J n ω t))
    (τ : ℕ→Ω→Icc (0:ℝ) T)
    (hend : ∀ω,∃N:ℕ,∀n≥N,(τ n ω).1=T)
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
    filter_upwards [hcompat] with ω hω
    obtain ⟨N,hN⟩:=hend ω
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

namespace OriginalLSVCoefficientValues

/-- For a continuous unit-bracket driver and a progressive integrand of finite
pathwise energy, construct one continuous local integral. Its actual stopped
processes are finite-energy stochastic integrals and true martingales. All
stopping times, integrals, compatibility identities and the gluing are outputs.
The only augmentation is the explicitly constructed relative completion. -/
theorem progressive_exists_continuous_local_integral
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (hWc : ∀ω,Continuous (W · ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hpath : ∀ᵐω∂μ,IntegrableOn (fun s=>(d.progressiveRealExtension hT.le U s ω)^2) (Ioc 0 d.T)) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
      ∃τ : ℕ→Ω→Icc (0:ℝ) d.T,
        (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
          (fun ω=>(τ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
        (∀ω,Monotone (τ · ω)) ∧ (∀ω,∃N:ℕ,∀n≥N,(τ n ω).1=d.T) ∧
        ∀n,Martingale (fun t ω=>B ω (min t (τ n ω))) (relativeCompletedFiltration μ ℱ) μ ∧
          d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
            (d.progressiveRealExtension hT.le (stoppedIntegrand U (τ n)))
            (fun t ω=>B ω (min t (τ n ω))) := by
  letI : Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT.le⟩⟩
  obtain ⟨τ,hτ,hτmono,hτend,hE⟩:=d.progressive_exists_energy_stopping_times hT μ ℱ U hU hpath
  have hUc : IsStronglyProgressive (relativeCompletedFiltration μ ℱ) U := by
    intro t
    exact (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hWm:=martingale_relativeCompleted μ ℱ W hW
  have hQm:=martingale_relativeCompleted μ ℱ _ hQ
  have hex (n : ℕ) : ∃J : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable J ∧
      Martingale (fun t ω=>J ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
        (d.progressiveRealExtension hT.le (stoppedIntegrand U (τ n))) (fun t ω=>J ω t) := by
    have hh:=d.exists_continuous_finiteEnergyItoIntegral_of_progressive hT μ _ W hWm hQm hW2 hWc
      (stoppedIntegrand U (τ n)) (stoppedIntegrand_progressive _ U hUc (τ n) (hτ n))
      (d.stoppedIntegrand_memLp_of_energy_bound hT.le μ _ U hUc (τ n) (hτ n) hpath
        (n+1:ℝ) (hE.mono (fun ω hω=>hω n)))
    simpa only [relativeCompletedFiltration_idempotent] using hh
  choose J hJm hJM hJI using hex
  have hco (n m : ℕ) (hnm : n≤m) : ∀ᵐω∂μ,∀t≤τ n ω,J n ω t=J m ω t := by
    apply (hJI n).eq_before_stop (hT:=hT) (hJI m) (hJm n) (hJm m)
      (hJM n).stronglyAdapted (hJM m).stronglyAdapted hWm hQm hW2 (τ n) (hτ n)
    apply ae_of_all
    intro ω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact d.stoppedIntegrands_agree_before hT.le U (τ n) (τ m) (fun ω=>hτmono ω hnm) ω s hs
  have hcompat : ∀ᵐω∂μ,∀n m,n≤m→∀t≤τ n ω,J n ω t=J m ω t :=
    ae_all_iff.mpr (fun n=>ae_all_iff.mpr (fun m=>by
      by_cases hnm:n≤m
      · exact (hco n m hnm).mono (fun ω hω _=>hω)
      · exact ae_of_all _ (fun _ h=>False.elim (hnm h))))
  obtain ⟨B,hBm,hBa,hBe⟩:=exists_continuous_gluing_of_compatible_stops μ d.T hT.le
    (relativeCompletedFiltration μ ℱ) J (fun n=>(hJM n).stronglyAdapted) τ hτend hcompat
  rw [relativeCompletedFiltration_idempotent] at hBa
  refine ⟨B,hBm,hBa,τ,hτ,hτmono,hτend,?_⟩
  intro n
  have hafter:=(hJI n).stopped_field_constant_after (hT:=hT) (τ n) (hτ n) (hJM n).stronglyAdapted hWm hQm hW2
  have he : ∀ᵐω∂μ,∀t,J n ω t=B ω (min t (τ n ω)) := by
    filter_upwards [hBe,hafter] with ω hb ha
    intro t
    rw [hb n _ (min_le_right _ _)]
    by_cases ht:t≤τ n ω
    · rw [min_eq_left ht]
    · rw [min_eq_right (le_of_not_ge ht)]; exact ha t (le_of_not_ge ht)
  have hstopa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω (min t (τ n ω))) := by
    have hh:=hBa.stoppedProcess (fun ω=>(B ω).continuous) (hτ n)
    intro t
    convert hh t using 1
    funext ω
    unfold stoppedProcess
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  exact ⟨(hJM n).congr hstopa (fun t=>he.mono (fun ω hω=>hω t)),
    (hJI n).congr_integral (fun t=>he.mono (fun ω hω=>hω t))⟩

end OriginalLSVCoefficientValues
end
end LSV
