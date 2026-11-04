import LSV.Classical.ActualEntropyBV
import LSV.TorusGaussianEntropyLower

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The Gaussian reference lower bound holds on the actual finite cells.
The second moment is retained explicitly; no period-dependent entropy lower
constant and no a priori uniform bound on the finite densities is used. -/
theorem selected_entropy_gaussian_lower (n : ℕ) (c : ℝ) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      -(S.trajectory n).momentInterpolant (fun z => (z.2-c)^2) t-
        Real.log (Real.sqrt Real.pi) ≤ S.entropy n t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hc : t∈Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ hc
  let d := (S.trajectory n).D i.succ
  have hprof := (S.trajectory n).profile i.succ
  have hm : (∫ x in Icc 0 d.Lx, d.q x)=1 := by
    rw [hprof.1,hprof.2.2]
    exact g.mass_q _ (g.time_mem (n+1) (Nat.succ_pos n) i.succ)
  have hb := d.entropy_gaussian_lower c hm
  have he : S.entropy n t=d.conditionalEntropy :=
    finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t hi
  have hmoment := (S.trajectory n).momentInterpolant_on_cell
    (fun z : ℝ × ℝ => (z.2-c)^2) i t hi.1 hi.2
  rw [he,hmoment]
  dsimp only [densityTestPairing]
  rw [hprof.1,hprof.2.1] at hb
  exact hb

/-- Gaussian reference lower bound for the SAME weak density. It follows
from strong entropy and moment convergence on a fixed torus, and therefore
has no differentiability or strict positivity premise on that density.
The normalization sqrt(pi) is independent of the torus period. -/
theorem actual_limit_entropy_gaussian_lower (L : S.StrongDensityLimit) (c : ℝ) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      -S.densityMoment L (fun z => (z.2-c)^2) t-
        Real.log (Real.sqrt Real.pi) ≤ S.limitConditionalEntropy L t := by
  have htime : activeTimeMeasure g.T=compactTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  have he := S.actual_conditional_entropy_time_L1 L
  rw [htime] at he
  have hei (j : ℕ) : Integrable (S.entropy (L.index j)) (compactTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).restrict
  obtain ⟨k,hk,hE⟩ := exists_subsequence_ae_of_L1
    (fun j => S.entropy (L.index j)) (S.limitConditionalEntropy L) hei he.1 he.2
  have hm := S.actual_moment_L1_limit L (fun z : ℝ × ℝ => (z.2-c)^2) (by fun_prop)
  obtain ⟨j,hj,hM⟩ := exists_subsequence_ae_of_L1
    (fun i => (S.trajectory (L.index (k i))).momentInterpolant (fun z => (z.2-c)^2))
    (S.densityMoment L (fun z => (z.2-c)^2)) (fun i => hm.1 (k i)) hm.2.1
    (hm.2.2.comp hk.tendsto_atTop)
  have hlower (i : ℕ) : ∀ᵐ t ∂compactTimeMeasure g.T,
      -(S.trajectory (L.index (k (j i)))).momentInterpolant (fun z => (z.2-c)^2) t-
        Real.log (Real.sqrt Real.pi) ≤ S.entropy (L.index (k (j i))) t := by
    rw [← htime]
    exact S.selected_entropy_gaussian_lower _ c
  filter_upwards [hE,hM,ae_all_iff.mpr hlower] with t hEt hMt hlt
  have hconv := (hEt.comp hj.tendsto_atTop).add hMt
  have hb : -Real.log (Real.sqrt Real.pi) ≤
      S.limitConditionalEntropy L t+S.densityMoment L (fun z => (z.2-c)^2) t :=
    ge_of_tendsto hconv (Eventually.of_forall (fun i => by
      dsimp only [Function.comp_apply]
      linarith [hlt i]))
  linarith

end ClassicalSelectedFiniteDensitySequence
end
end LSV
