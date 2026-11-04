import LSV.SelectedExponentialEntropyBudget
import LSV.Classical.SelectedEntropyCoercivity
import LSV.NonnegativeFatouMovingBound

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem selected_entropyDissipation_nonnegative (n : ℕ) (t : ℝ) :
    0≤S.entropyDissipation n t :=
  finiteCellStep_nonnegative _ _ (fun i => ((S.trajectory n).D i.succ).dissipation_nonnegative) t

/-- The threshold estimate implies a global affine bound. No weak-limit
coercivity is being inferred from lower semicontinuity here. -/
theorem selected_exponential_entropy_bound (Q : ℝ) (hQ : 0<Q)
    (hc : ∀ n, ∀ᵐ t ∂activeTimeMeasure g.T, Real.log 2≤S.entropy n t →
      Real.exp (2*S.entropy n t)≤4*Q*S.entropyDissipation n t) (n : ℕ) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Real.exp (2*S.entropy n t)≤4+4*Q*S.entropyDissipation n t := by
  filter_upwards [hc n] with t ht
  by_cases hh : Real.log 2≤S.entropy n t
  · linarith [ht hh]
  · have he := Real.exp_le_exp.mpr (show 2*S.entropy n t≤Real.log 4 by
      have hl : Real.log (4:ℝ)=2*Real.log 2 := by
        rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring
      rw [hl]; linarith [lt_of_not_ge hh])
    rw [Real.exp_log (by norm_num : (0:ℝ)<4)] at he
    have hn := mul_nonneg (show 0≤4*Q by positivity) (S.selected_entropyDissipation_nonnegative n t)
    linarith

theorem selected_exponential_entropy_integrable (Q : ℝ) (hQ : 0<Q)
    (hc : ∀ n, ∀ᵐ t ∂activeTimeMeasure g.T, Real.log 2≤S.entropy n t →
      Real.exp (2*S.entropy n t)≤4*Q*S.entropyDissipation n t) (n : ℕ) :
    Integrable (fun t => Real.exp (2*S.entropy n t)) (activeTimeMeasure g.T) := by
  have hiE : Integrable (S.entropy n) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hiD : Integrable (S.entropyDissipation n) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hm := Real.continuous_exp.comp_aestronglyMeasurable (hiE.aestronglyMeasurable.const_mul 2)
  apply ((integrable_const (4:ℝ)).add (hiD.const_mul (4*Q))).mono' hm
  filter_upwards [S.selected_exponential_entropy_bound Q hQ hc n] with t ht
  simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply] using ht

/-- The actual limit entropy has an exponential L1 budget. This is Fatou
for the entropy itself, not a claim about convergence of gradient energies. -/
theorem actual_limit_exponential_entropy_integrable (hg : g.SmoothFactorTimeProfile)
    (hL : 1≤g.initial.Ly) (L : S.StrongDensityLimit) :
    Integrable (fun t => Real.exp (2*S.limitConditionalEntropy L t)) (activeTimeMeasure g.T) := by
  obtain ⟨Q,hQ,hc⟩ := S.actual_selected_entropy_threshold_coercivity hg hL
  obtain ⟨B,hB,hbudget⟩ := S.actual_dissipation_sum_budget hg
  have htime : (activeTimeMeasure g.T).real univ=g.T := by
    simp [activeTimeMeasure,Measure.real,Real.volume_Ioc,g.positive_T.le]
  have hb (n : ℕ) : (∫ t, Real.exp (2*S.entropy n t) ∂activeTimeMeasure g.T)≤4*g.T+4*Q*B := by
    have hiD : Integrable (S.entropyDissipation n) (activeTimeMeasure g.T) :=
      (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
    have hh := integral_mono_ae (S.selected_exponential_entropy_integrable Q hQ hc n)
      ((integrable_const (4:ℝ)).add (hiD.const_mul (4*Q)))
      (S.selected_exponential_entropy_bound Q hQ hc n)
    change (∫ t, Real.exp (2*S.entropy n t) ∂activeTimeMeasure g.T)≤∫ t, 4+4*Q*S.entropyDissipation n t ∂activeTimeMeasure g.T at hh
    rw [integral_add (integrable_const (4:ℝ)) (hiD.const_mul (4*Q)),
      integral_const_mul,integral_const,htime,smul_eq_mul] at hh
    have hDb : (∫ t, S.entropyDissipation n t ∂activeTimeMeasure g.T)≤B := by
      have hiDfull : Integrable (S.entropyDissipation n) volume := finiteCellStep_integrable _ _
      have hbfull := integral_mono_measure (μ := activeTimeMeasure g.T) (ν := volume) Measure.restrict_le_self
        (ae_of_all _ (fun t => S.selected_entropyDissipation_nonnegative n t)) hiDfull
      have he : (∫ t, S.entropyDissipation n t)=
          ∑ j : Fin (n+1), g.tau (n+1)*((S.trajectory n).D j.succ).dissipation :=
        finiteCellStep_integral _ (g.tau_positive _ (Nat.succ_pos n)).le _
      rw [he] at hbfull
      exact hbfull.trans (hbudget n)
    nlinarith
  have hE := S.actual_conditional_entropy_time_L1 L
  have hi (j : ℕ) : Integrable (S.entropy (L.index j)) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  obtain ⟨k,hk,hkae⟩ := exists_subsequence_ae_of_L1 (fun j => S.entropy (L.index j))
    (S.limitConditionalEntropy L) hi hE.1 hE.2
  have hm := Real.continuous_exp.comp_aestronglyMeasurable (hE.1.aestronglyMeasurable.const_mul 2)
  exact (nonnegative_fatou_bound (fun j t => Real.exp (2*S.entropy (L.index (k j)) t))
    (fun t => Real.exp (2*S.limitConditionalEntropy L t)) (4*g.T+4*Q*B)
    (fun j => S.selected_exponential_entropy_integrable Q hQ hc _) hm
    (fun j => ae_of_all _ (fun t => (Real.exp_pos _).le))
    (ae_of_all _ (fun t => (Real.exp_pos _).le)) (fun j => hb _)
    (hkae.mono (fun t ht => Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul 2)))).1
end ClassicalSelectedFiniteDensitySequence
end
end LSV
