import LSV.PlanarKilledOccupation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Restricting the actual path law to survival can only decrease its
time marginal. The comparison uses that very path law, not a reference
probability supplied independently. -/
theorem planarKilledLaw_le_marginal (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T) :
    planarKilledLaw T P R t≤(planarPathMarginal T hT P t.1:Measure (ℝ×ℝ)) := by
  rw [planarPathMarginal_of_mem T hT P t]
  change ((P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).restrict
    {f | PlanarPathAlive R t f}).map (fun f=>f t)≤
    (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).map (fun f=>f t)
  exact Measure.map_mono Measure.restrict_le_self (ContinuousMap.measurable_eval t)

theorem planarKilledLaw_marginal_test_bound (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (f : ℝ×ℝ→ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀z,|f z|≤B) :
    |(∫z,f z ∂(planarPathMarginal T hT P t.1:Measure (ℝ×ℝ)))-
      (∫z,f z ∂planarKilledLaw T P R t)|≤
        B*(1-(planarKilledLaw T P R t).real univ) := by
  rw [abs_sub_comm]
  exact dominated_subprobability_test_bound (planarPathMarginal T hT P t.1)
    (planarKilledLaw T P R t) (planarKilledLaw_le_marginal T hT P R t) f hf B hB hb

/-- A vanishing killed-mass deficit makes killing invisible to every
bounded measurable observation, even when the path probabilities vary
with the localization index. No common probability space is needed. -/
theorem planarKilledLaw_marginal_test_difference_tendsto (T : ℝ) (hT : 0≤T)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℕ→ℝ) (t : Icc (0:ℝ) T)
    (hm : Tendsto (fun n=>1-(planarKilledLaw T (P n) (R n) t).real univ) atTop (𝓝 0))
    (f : ℝ×ℝ→ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀z,|f z|≤B) :
    Tendsto (fun n=>(∫z,f z ∂(planarPathMarginal T hT (P n) t.1:Measure (ℝ×ℝ)))-
      (∫z,f z ∂planarKilledLaw T (P n) (R n) t)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n=>norm_nonneg _) (fun n=>?_)
    (by simpa only [mul_zero] using hm.const_mul B)
  simpa only [Real.norm_eq_abs] using
    planarKilledLaw_marginal_test_bound T hT (P n) (R n) t f hf B hB hb

/-- Identification of bounded test limits passes from the killed laws
to the genuine marginal of each separately constructed path probability.
There is no coupling or consistency hypothesis between those probabilities. -/
theorem planarPathMarginal_test_tendsto_of_killed (T : ℝ) (hT : 0≤T)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℕ→ℝ) (t : Icc (0:ℝ) T)
    (q : ProbabilityMeasure (ℝ×ℝ))
    (hm : Tendsto (fun n=>1-(planarKilledLaw T (P n) (R n) t).real univ) atTop (𝓝 0))
    (f : ℝ×ℝ→ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀z,|f z|≤B)
    (hk : Tendsto (fun n=>∫z,f z ∂planarKilledLaw T (P n) (R n) t)
      atTop (𝓝 (∫z,f z ∂(q:Measure (ℝ×ℝ))))) :
    Tendsto (fun n=>∫z,f z ∂(planarPathMarginal T hT (P n) t.1:Measure (ℝ×ℝ)))
      atTop (𝓝 (∫z,f z ∂(q:Measure (ℝ×ℝ)))) := by
  have hd := planarKilledLaw_marginal_test_difference_tendsto T hT P R t hm f hf B hB hb
  simpa only [sub_add_cancel,zero_add] using hd.add hk

theorem planarPathMarginal_all_tests_tendsto_of_killed (T : ℝ) (hT : 0≤T)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℕ→ℝ) (t : Icc (0:ℝ) T)
    (q : ProbabilityMeasure (ℝ×ℝ))
    (hm : Tendsto (fun n=>1-(planarKilledLaw T (P n) (R n) t).real univ) atTop (𝓝 0))
    (hk : ∀ (f : ℝ×ℝ→ℝ),Measurable f→(∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
      Tendsto (fun n=>∫z,f z ∂planarKilledLaw T (P n) (R n) t)
        atTop (𝓝 (∫z,f z ∂(q:Measure (ℝ×ℝ))))) :
    ∀ (f : ℝ×ℝ→ℝ),Measurable f→(∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
      Tendsto (fun n=>∫z,f z ∂(planarPathMarginal T hT (P n) t.1:Measure (ℝ×ℝ)))
        atTop (𝓝 (∫z,f z ∂(q:Measure (ℝ×ℝ)))) := by
  rintro f hf ⟨B,hB,hb⟩
  exact planarPathMarginal_test_tendsto_of_killed T hT P R t q hm f hf B hB hb
    (hk f hf ⟨B,hB,hb⟩)

theorem planarPath_exit_probability_eq_deficit (T : ℝ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T) :
    (P:Measure _).real {f | ¬PlanarPathAlive R t f}=
      1-(planarKilledLaw T P R t).real univ := by
  change (P:Measure _).real ({f | PlanarPathAlive R t f}ᶜ)=_
  rw [probReal_compl_eq_one_sub (planarPathAlive_measurableSet R t),planarKilledLaw_mass]

/-- Vanishing killed mass deficit is exactly vanishing probability of
leaving the domain by the given time, even for different path laws. -/
theorem planarPath_exit_probability_tendsto (T : ℝ)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℕ→ℝ) (t : Icc (0:ℝ) T)
    (hm : Tendsto (fun n=>1-(planarKilledLaw T (P n) (R n) t).real univ) atTop (𝓝 0)) :
    Tendsto (fun n=>(P n:Measure _).real {f | ¬PlanarPathAlive (R n) t f})
      atTop (𝓝 0) := by
  simpa only [planarPath_exit_probability_eq_deficit] using hm

/-- The full-horizon exit probability vanishes. Survival at T is the
strict whole-path survival event, not the impossible inequality T<τ. -/
theorem planarPath_terminal_exit_probability_tendsto (T : ℝ) (hT : 0≤T)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℕ→ℝ)
    (hm : Tendsto (fun n=>1-(planarKilledLaw T (P n) (R n) ⟨T,hT,le_rfl⟩).real univ)
      atTop (𝓝 0)) :
    Tendsto (fun n=>(P n:Measure _).real
      {f | ¬PlanarPathAlive (R n) ⟨T,hT,le_rfl⟩ f}) atTop (𝓝 0) :=
  planarPath_exit_probability_tendsto T P R ⟨T,hT,le_rfl⟩ hm

end
end LSV
