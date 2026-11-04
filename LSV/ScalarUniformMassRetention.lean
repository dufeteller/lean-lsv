import LSV.ScalarTightnessCutoff

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The cutoff cost is uniform in time and in every sufficiently large
torus. The derivative budgets here are supplied by the proved cutoff lemma,
not assumptions on the original coefficients or initial distribution. -/
theorem scalarCenteredLaw_cutoff_time_cost (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (B₁ B₂ : ℝ) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
    (hb : ∀ m x, |deriv (scalarTightnessCutoff m) x|≤B₁/((m:ℝ)+1) ∧
      |deriv (deriv (scalarTightnessCutoff m)) x|≤B₂/((m:ℝ)+1)^2)
    (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, ∀ hlam : 0≤lam,
      ∀ μ₀ : ProbabilityMeasure (ℝ × ℝ), ∀ t : ℝ, ∀ ht : t∈Icc 0 d.T,
      |(∫ x, scalarTightnessCutoff m x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t ht : Measure ℝ))-
        (∫ x, scalarTightnessCutoff m x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ 0 ⟨le_rfl,hT.le⟩ : Measure ℝ))|≤
          scalarCutoffTimeCost d.amax d.T B₁ B₂ m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*((m:ℝ)+1)))] with n hn
  intro lam hlam μ₀ t ht
  have hmargin : 2*((m:ℝ)+1)<(d.scalarWeakInput hT n lam hlam μ₀).L/2 := by
    change 2*((m:ℝ)+1)<(2*driftTorusRadius n)/2
    dsimp only [driftTorusRadius]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh := (d.scalarClassicalDensity hT n lam hlam μ₀).centered_compact_moment_time_bound
    (scalarTightnessCutoff m) (coefficientFactorCutoff m).contDiff (2*((m:ℝ)+1))
    (scalarTightnessCutoff_zero m) hmargin d.amax (B₁/((m:ℝ)+1)) (B₂/((m:ℝ)+1)^2)
    (d.scalarWeakInput_upper_bound hT n lam hlam μ₀)
    (fun x => (hb m x).1) (fun x => (hb m x).2) 0 t ⟨le_rfl,hT.le⟩ ht
  rw [sub_zero,abs_of_nonneg ht.1] at hh
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left ht.2
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  positivity

/-- Every fixed probability initially has nearly all its mass under a
large cutoff. Weak convergence of the concrete initial laws and the
uniform cutoff evolution propagate this fact to the whole interval [0,T].
No moment, density, or support restriction on the original law is assumed. -/
theorem scalarCenteredLaw_eventual_mass_retention (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, ∀ ht : t∈Icc 0 d.T,
      1-(∫ x, scalarTightnessCutoff m x
        ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t ht : Measure ℝ))≤ε := by
  obtain ⟨B₁,B₂,hB₁,hB₂,hb⟩ := scalarTightnessCutoff_derivative_budgets
  have hin := (scalarTightnessCutoff_integral_tendsto (μ₀.map Prod.fst)).eventually
    (lt_mem_nhds (by linarith : 1-ε/3<1))
  have hcost := (scalarCutoffTimeCost_tendsto d.amax d.T B₁ B₂).eventually
    (gt_mem_nhds (by linarith : (0:ℝ)<ε/3))
  obtain ⟨m,hm,hmc⟩ := (hin.and hcost).exists
  have hinit := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (d.scalarCenteredLaw_initial_tendsto hT lam hlam μ₀) (scalarTightnessCutoff m)
  have hin' := hinit.eventually (lt_mem_nhds (by
    linarith : (∫ x, scalarTightnessCutoff m x ∂(μ₀.map Prod.fst : Measure ℝ))-ε/3 <
      ∫ x, scalarTightnessCutoff m x ∂(μ₀.map Prod.fst : Measure ℝ)))
  refine ⟨m,?_⟩
  filter_upwards [hin',d.scalarCenteredLaw_cutoff_time_cost hT B₁ B₂ hB₁ hB₂ hb m] with n hn hc
  intro t ht
  have htbound := (abs_le.mp (hc lam hlam μ₀ t ht)).1
  linarith

end OriginalLSVCoefficientValues
end
end LSV
