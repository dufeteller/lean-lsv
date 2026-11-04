import LSV.Classical.ActualEntropyBV

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

private theorem nonnegative_time_L1_limit (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (μ : Measure ℝ) (hFi : ∀ n, Integrable (F n) μ) (hfi : Integrable f μ)
    (hconv : Tendsto (fun n => ∫ t, |F n t-f t| ∂μ) atTop (𝓝 0))
    (hpos : ∀ n t, 0 ≤ F n t) : 0 ≤ᵐ[μ] f := by
  obtain ⟨k,_,hk⟩ := exists_subsequence_ae_of_L1 F f hFi hfi hconv
  filter_upwards [hk] with t ht
  exact ge_of_tendsto ht (Eventually.of_forall (fun n => hpos (k n) t))

/-- Positivity of every actual source survives the genuine time-L1 limit.
In particular the absolute source in the BV estimate is the same source,
not an extra absolute-value budget assumption. -/
theorem actual_entropy_sources_nonnegative (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      0 ≤ S.limitEntropyHSource L t ∧ 0 ≤ S.limitEntropyJSource L t ∧
      0 ≤ S.limitEntropyHxSource L t ∧ 0 ≤ S.limitEntropySource L t := by
  have hH := S.actual_entropyH_source_time_L1 hg L
  have hJ := S.actual_entropyJ_source_time_L1 hg L
  have hX := S.actual_entropyHx_source_time_L1 hg L
  have hHp : 0 ≤ᵐ[volume] S.limitEntropyHSource L :=
    nonnegative_time_L1_limit (fun n => S.entropyHSource (L.index n)) _ _
      (fun n => finiteCellStep_integrable _ _) hH.1 hH.2 (fun n t => by
        apply finiteCellStep_nonnegative
        intro i
        apply integral_nonneg
        intro x
        apply integral_nonneg
        intro y
        exact mul_nonneg (((S.trajectory (L.index n)).D i.succ).pp (x,y)).le
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hJp : 0 ≤ᵐ[activeTimeMeasure g.T] S.limitEntropyJSource L :=
    nonnegative_time_L1_limit (fun n => S.entropyJSource (L.index n)) _ _
      (fun n => (finiteCellStep_integrable _ _).restrict) hJ.1 hJ.2 (fun n t => by
        apply finiteCellStep_nonnegative
        intro i
        let d := (S.trajectory (L.index n)).D i.succ
        apply integral_nonneg
        intro x
        exact mul_nonneg (div_nonneg (mul_nonneg (d.q_pos x).le (sq_nonneg _)) (d.pa x).le)
          (d.conditional_centering_estimates x).1)
  have hXp : 0 ≤ᵐ[activeTimeMeasure g.T] S.limitEntropyHxSource L :=
    nonnegative_time_L1_limit (fun n => S.entropyHxSource (L.index n)) _ _
      (fun n => (finiteCellStep_integrable _ _).restrict) hX.1 hX.2 (fun n t => by
        apply finiteCellStep_nonnegative
        intro i
        let d := (S.trajectory (L.index n)).D i.succ
        apply integral_nonneg
        intro x
        apply integral_nonneg
        intro y
        exact mul_nonneg (mul_nonneg (d.aw_pos (x,y)).le (d.pp (x,y)).le) (sq_nonneg _))
  filter_upwards [hHp.filter_mono (ae_mono Measure.restrict_le_self),hJp,hXp] with t ht hj hx
  change 0 ≤ S.limitEntropyHSource L t at ht
  change 0 ≤ S.limitEntropyJSource L t at hj
  change 0 ≤ S.limitEntropyHxSource L t at hx
  refine ⟨ht,hj,hx,?_⟩
  exact div_nonneg (by linarith : 0 ≤ 2*S.limitEntropyHSource L t+
    S.limitEntropyJSource L t/2+S.limitEntropyHxSource L t/2) (by linarith [g.rhoStar_lt_one])

/-- Aggregation of the uniform H, J, Hx estimates on a positive-time
interval. The explicit constant only uses those three estimates, the
correlation gap and the interval endpoints. -/
theorem actual_source_interval_budget_of_components (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (s CH CJ CX : ℝ) (hs : 0 < s) (hsT : s < g.T)
    (hCJ : 0 ≤ CJ)
    (hH : ∀ᵐ t ∂activeTimeMeasure g.T, S.limitEntropyHSource L t ≤ CH)
    (hJ : ∀ᵐ t ∂activeTimeMeasure g.T, S.limitEntropyJSource L t ≤ CJ*(1+1/t))
    (hX : ∀ᵐ t ∂activeTimeMeasure g.T, S.limitEntropyHxSource L t ≤ CX) :
    (∫ t in s..g.T, |S.limitEntropySource L t|) ≤
      (g.T-s)*((2*CH+CJ*(1+1/s)/2+CX/2)/(1-g.rhoStar)) := by
  let C := (2*CH+CJ*(1+1/s)/2+CX/2)/(1-g.rhoStar)
  have hsub : Icc s g.T ⊆ Ioc 0 g.T := fun t ht => ⟨hs.trans_le ht.1,ht.2⟩
  have hb : ∀ᵐ t ∂volume.restrict (Icc s g.T), |S.limitEntropySource L t| ≤ C := by
    have hp := S.actual_entropy_sources_nonnegative hg L
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hH,
      ae_restrict_of_ae_restrict_of_subset hsub hJ,
      ae_restrict_of_ae_restrict_of_subset hsub hX,
      ae_restrict_of_ae_restrict_of_subset hsub hp,
      ae_restrict_mem measurableSet_Icc] with t hht hjt hxt hpt htt
    rw [abs_of_nonneg hpt.2.2.2]
    have hrecip : 1/t ≤ 1/s := one_div_le_one_div_of_le hs htt.1
    have hjb := hjt.trans (mul_le_mul_of_nonneg_left (add_le_add_right hrecip 1) hCJ)
    apply div_le_div_of_nonneg_right _ (by linarith [g.rhoStar_lt_one])
    linarith
  have hi := active_time_intervalIntegrable (S.actual_limit_entropy_source_integrable hg L).abs
    s g.T hs hsT.le le_rfl
  have hh := intervalIntegral.integral_mono_ae_restrict hsT.le hi
    (intervalIntegrable_const (c := C)) hb
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh

end ClassicalSelectedFiniteDensitySequence
end
end LSV
