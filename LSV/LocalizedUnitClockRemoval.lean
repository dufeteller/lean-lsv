import LSV.LocalizedStoppingPythagoras
import LSV.LocalizedNormalizedPair
import LSV.MeanSquareMeasurableFactor
import LSV.L2MartingaleLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous process with constructed square-integrable stopped
martingales and stopped unit clocks is a genuine square-integrable
martingale with genuine unit quadratic compensator. The localizers are
removed in mean square, not by assuming uniform integrability. -/
theorem unit_clock_remove_localizers
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hMa:StronglyAdapted ℱ M)
    (hMc:∀ω,Continuous (M · ω)) (hM0:M ⊥=ᵐ[μ]0)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T)
    (hσ:∀n,IsStoppingTime ℱ (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hmono:∀ᵐω∂μ,Monotone (σ · ω))
    (hend:∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T)
    (hM:∀n,Martingale (fun t ω=>M (min t (σ n ω)) ω) ℱ μ)
    (hM2:∀n t,MemLp (fun ω=>M (min t (σ n ω)) ω) 2 μ)
    (hQ:∀n,Martingale (fun t ω=>(M (min t (σ n ω)) ω)^2-(min t (σ n ω)).1) ℱ μ) :
    Martingale M ℱ μ ∧ (∀t,MemLp (M t) 2 μ) ∧
    Martingale (fun t ω=>(M t ω)^2-t.1) ℱ μ ∧
    ∀t,Tendsto (fun n=>∫ω,(M (min t (σ n ω)) ω-M t ω)^2 ∂μ) atTop (𝓝 0) := by
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  let S:=fun n t ω=>M (min t (σ n ω)) ω
  let A:=fun n (t:Icc (0:ℝ) d.T) ω=>(min t (σ n ω)).1
  have hAm (n:ℕ) (t:Icc (0:ℝ) d.T):Measurable (A n t):=
    measurable_subtype_coe.comp (measurable_const.min (d.finite_stoppingTime_measurable ℱ (σ n) (hσ n)))
  have hAi (n:ℕ) (t:Icc (0:ℝ) d.T):Integrable (A n t) μ :=
    (integrable_const d.T).mono' (hAm n t).aestronglyMeasurable (ae_of_all _ (fun ω=>by
      rw [Real.norm_of_nonneg (min t (σ n ω)).2.1];exact (min t (σ n ω)).2.2))
  have henergy (n:ℕ) (t:Icc (0:ℝ) d.T):(∫ω,(S n t ω)^2 ∂μ)=∫ω,A n t ω ∂μ := by
    have hh:=integral_congr_ae ((hQ n).condExp_ae_eq (show (⊥:Icc (0:ℝ) d.T)≤t from bot_le))
    rw [integral_condExp (ℱ.le ⊥)] at hh
    have hz:(∫ω,(M (min (⊥:Icc (0:ℝ) d.T) (σ n ω)) ω)^2-
        (min (⊥:Icc (0:ℝ) d.T) (σ n ω)).1 ∂μ)=0 := by
      calc
        _=∫_ω,(0:ℝ) ∂μ:=integral_congr_ae (hM0.mono (fun _ h=>by simp [h]))
        _=0:=integral_zero _ _
    change (∫ω,(S n t ω)^2-A n t ω ∂μ)=_ at hh
    rw [hz,integral_sub (hM2 n t).integrable_sq (hAi n t)] at hh
    exact sub_eq_zero.mp hh
  have halim (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,A n t ω ∂μ) atTop (𝓝 t.1) := by
    have hl:∀ᵐω∂μ,Tendsto (fun n=>A n t ω) atTop (𝓝 t.1) := by
      filter_upwards [hend] with ω hω
      obtain ⟨N,hN⟩:=hω
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp only [A]
      have hs:σ n ω=tT:=Subtype.ext (hN n hn)
      rw [hs,min_eq_left (show t≤tT from t.2.2)]
    have hh:=tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n=>A n t) (f:=fun _=>t.1)
      (fun _=>d.T) (fun n=>(hAm n t).aestronglyMeasurable) (integrable_const _)
      (fun n=>ae_of_all _ (fun ω=>by rw [Real.norm_of_nonneg (min t (σ n ω)).2.1];exact (min t (σ n ω)).2.2)) hl
    simpa using hh
  have hal1 (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,|A n t ω-t.1| ∂μ) atTop (𝓝 0) := by
    have he (n:ℕ):(∫ω,|A n t ω-t.1| ∂μ)=t.1-(∫ω,A n t ω ∂μ) := by
      have hp:∀ω,|A n t ω-t.1|=t.1-A n t ω:=fun ω=>abs_sub_comm _ _ |>.trans
        (abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)))
      simp_rw [hp]
      rw [integral_sub (integrable_const _) (hAi n t)]
      simp
    simp only [he]
    simpa only [sub_self] using (tendsto_const_nhds (x:=t.1)).sub (halim t)
  have hterm (n:ℕ) (ω:Ω):min tT (σ n ω)=σ n ω:=min_eq_right (σ n ω).2.2
  let v:=fun n=>∫ω,A n tT ω ∂μ
  have hv:Tendsto v atTop (𝓝 d.T):=halim tT
  have hvb (n:ℕ):v n≤d.T := by
    have hh:=integral_mono (hAi n tT) (integrable_const d.T) (fun ω=>(min tT (σ n ω)).2.2)
    simpa [v] using hh
  have hdiff (n m:ℕ) (hnm:n≤m):(∫ω,(S m tT ω-S n tT ω)^2 ∂μ)=v m-v n := by
    have hp:=d.continuous_martingale_stopping_pythagoras hT μ ℱ (S m) (hM m)
      (fun ω=>(hMc ω).comp (continuous_id.min continuous_const)) (hM2 m tT) (σ n) (hσ n)
    have he:(fun ω=>S m (σ n ω) ω)=ᵐ[μ]S n tT := by
      filter_upwards [hmono] with ω hω
      dsimp only [S]
      rw [min_eq_left (hω hnm),hterm]
    calc
      _=(∫ω,(S m tT ω-S m (σ n ω) ω)^2 ∂μ):=
        integral_congr_ae (he.mono (fun _ h=>by dsimp only at h ⊢;rw [h]))
      _=(∫ω,(S m tT ω)^2 ∂μ)-(∫ω,(S m (σ n ω) ω)^2 ∂μ):=hp
      _=(∫ω,(S m tT ω)^2 ∂μ)-(∫ω,(S n tT ω)^2 ∂μ):=by
        rw [integral_congr_ae (he.mono (fun _ h=>congrArg (fun x:ℝ=>x^2) h))]
      _=v m-v n:=by rw [henergy,henergy]
  have hcauchy:∀ε>0,∃N,∀m≥N,∀n≥N,(∫ω,(S m tT ω-S n tT ω)^2 ∂μ)<ε := by
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hv ε hε
    refine ⟨N,fun m hm n hn=>?_⟩
    by_cases hnm:n≤m
    · rw [hdiff n m hnm]
      have hh:=hN n hn
      simp only [Real.dist_eq] at hh
      linarith [hvb m,neg_le_abs (v n-d.T)]
    · have hswap:(∫ω,(S m tT ω-S n tT ω)^2 ∂μ)=(∫ω,(S n tT ω-S m tT ω)^2 ∂μ):=
        integral_congr_ae (ae_of_all _ (fun _=>sub_sq_comm _ _))
      rw [hswap,hdiff m n (le_of_not_ge hnm)]
      have hh:=hN m hm
      simp only [Real.dist_eq] at hh
      linarith [hvb n,neg_le_abs (v m-d.T)]
  obtain ⟨Y,hY,-⟩:=exists_L2_limit_of_square_cauchy μ (fun n=>S n tT)
    (fun n=>hM2 n tT) hcauchy
  obtain ⟨I,hIM,hI2,hIL,-⟩:=martingale_limit_of_terminal_L2_limit μ ℱ S hM hM2
    tT (fun t=>t.2.2) Y hY
  have hIe (t:Icc (0:ℝ) d.T):I t=ᵐ[μ]M t := by
    obtain ⟨k,hk,hkL⟩:=(tendstoInMeasure_of_square_error μ (fun n=>S n t) (I t)
      (fun n=>(hM2 n t).sub (hI2 t)) _ (hIL t) (fun _=>le_rfl)).exists_seq_tendsto_ae
    filter_upwards [hend,hkL] with ω hω hL
    obtain ⟨N,hN⟩:=hω
    have he:∀ᶠn in atTop,S (k n) t ω=M t ω := by
      filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop N)] with n hn
      dsimp only [S]
      have hs:σ (k n) ω=tT:=Subtype.ext (hN (k n) hn)
      rw [hs,min_eq_left (show t≤tT from t.2.2)]
    exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (he.mono (fun _ h=>h.symm)))
  have hMM:Martingale M ℱ μ:=hIM.congr hMa hIe
  have hMM2 (t:Icc (0:ℝ) d.T):MemLp (M t) 2 μ:=(hI2 t).ae_eq (hIe t)
  have hML (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,(S n t ω-M t ω)^2 ∂μ) atTop (𝓝 0) := by
    have he (n:ℕ):(∫ω,(S n t ω-M t ω)^2 ∂μ)=(∫ω,(S n t ω-I t ω)^2 ∂μ):=
      integral_congr_ae ((hIe t).mono (fun _ h=>by dsimp only at h ⊢;rw [h]))
    simpa only [he] using hIL t
  exact ⟨hMM,hMM2,martingale_square_compensator_of_limit μ ℱ S A hM2 hAi hQ M hMM hMM2
    (fun t=>t.1) hML hal1,hML⟩

end OriginalLSVCoefficientValues
end
end LSV
