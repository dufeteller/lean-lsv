import LSV.ActualEntropyHTimeLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualEntropyHSource

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def entropyHSource (n : ℕ) : ℝ → ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).sourceH)

def limitEntropyHSource (L : S.StrongDensityLimit) (t : ℝ) : ℝ :=
  ∫ z, g.timeEntropyH (t,z)*L.density (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly

theorem actual_entropyH_source_time_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitEntropyHSource L) volume ∧
      Tendsto (fun n => ∫ t, |S.entropyHSource (L.index n) t-S.limitEntropyHSource L t|)
        atTop (𝓝 0) := by
  let Fn := fun n (w : ℝ × (ℝ × ℝ)) =>
    (S.trajectory (L.index n)).gridSampledProduct g.timeEntropyH w.1 w.2
  let F := fun w : ℝ × (ℝ × ℝ) => g.timeEntropyH w*L.density w
  have hFi (n : ℕ) : Integrable (Fn n)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
    g.continuous_sampled_product_integrable g.timeEntropyH (g.timeEntropyH_continuous hg)
      (L.index n+1) (Nat.succ_pos _) (L.index n) (diagonalPenalty (L.index n)) (S.trajectory (L.index n))
  have hh := S.sampled_products_L1_tendsto g.timeEntropyH (g.timeEntropyH_continuous hg)
    L.index L.strict_index.tendsto_atTop L.density (L1.integrable_coeFn L.density)
    L.support (S.density_limit_L1_integral _ _ L.strong)
  have htime := marginal_L1_tendsto Fn F hFi hh.1 hh.2
  have he (n : ℕ) (t : ℝ) : (∫ z, Fn n (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
      S.entropyHSource (L.index n) t := by
    let s := S.trajectory (L.index n)
    have hcont (i : Fin (L.index n+1)) : Continuous
        (fun z => (((s.D i.succ).k z)^2+((s.D i.succ).driftRem z.2)^2)*(s.D i.succ).p z) :=
      (((s.D i.succ).smooth_k.continuous.pow 2).add
        (((s.D i.succ).smooth_driftRem.continuous.comp continuous_snd).pow 2)).mul (s.D i.succ).sp.continuous
    have hc (i : Fin (L.index n+1)) :
        (∫ z, (((s.D i.succ).k z)^2+((s.D i.succ).driftRem z.2)^2)*(s.D i.succ).p z
          ∂rectangleMeasure g.initial.Lx g.initial.Ly)=(s.D i.succ).sourceH := by
      have hLx : (s.D i.succ).Lx=g.initial.Lx := (s.profile _).1
      have hLy : (s.D i.succ).Ly=g.initial.Ly := (s.profile _).2.1
      have hI := rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly _ (hcont i)
      change _=∫ z, _ ∂rectangleMeasure g.initial.Lx g.initial.Ly at hI
      rw [← hI,← hLx,← hLy]
      congr 1
      funext x y
      exact mul_comm _ _
    dsimp [Fn]
    simp_rw [← g.trajectory_entropyH_sampling_identity]
    rw [finiteCell_spatial_integral _ _ _ _ _ hcont]
    simp_rw [hc]
    rfl
  simp_rw [he] at htime
  exact ⟨hh.1.integral_prod_left,htime⟩
end ClassicalSelectedFiniteDensitySequence

end
end LSV
