import LSV.PlanarGaussianKilledLawLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

def planarTimeDirac {T : ℝ} (t : Icc (0 : ℝ) T) :
    ProbabilityMeasure (Icc (0 : ℝ) T) := ⟨Measure.dirac t,inferInstance⟩

/-- Adjoin the deterministic observation time to the path law. -/
def planarTimeLiftLaw {T : ℝ} (t : Icc (0 : ℝ) T)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) T,ℝ × ℝ)) :
    ProbabilityMeasure (Icc (0 : ℝ) T × C(Icc (0 : ℝ) T,ℝ × ℝ)) :=
  ProbabilityMeasure.prod (planarTimeDirac t) P

/-- Both time and path law may vary. The observation times need not lie
on a common grid. -/
theorem planarTimeLiftLaw_tendsto {T : ℝ}
    (t : Icc (0 : ℝ) T) (tn : ℕ → Icc (0 : ℝ) T)
    (ht : Tendsto tn atTop (𝓝 t))
    (P : ProbabilityMeasure C(Icc (0 : ℝ) T,ℝ × ℝ))
    (Pn : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T,ℝ × ℝ))
    (hP : Tendsto Pn atTop (𝓝 P)) :
    Tendsto (fun j => planarTimeLiftLaw (tn j) (Pn j)) atTop (𝓝 (planarTimeLiftLaw t P)) := by
  have hd : Tendsto (fun j => planarTimeDirac (tn j)) atTop (𝓝 (planarTimeDirac t)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa only [planarTimeDirac, ProbabilityMeasure.coe_mk, integral_dirac, Function.comp_def] using (f.continuous.tendsto t).comp ht
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hd.prodMk_nhds hP)

/-- Restricting the lifted law by joint survival gives exactly the living
marginal of the original path law at its deterministic observation time. -/
theorem planarTimeLiftLaw_killed_eq {T : ℝ} (t : Icc (0 : ℝ) T)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) T,ℝ × ℝ)) (R : ℝ) :
    (((planarTimeLiftLaw t P : Measure
      (Icc (0 : ℝ) T × C(Icc (0 : ℝ) T,ℝ × ℝ))).restrict
      {w | PlanarPathAlive R w.1 w.2}).map (fun w => w.2 w.1)) =
    (((P : Measure C(Icc (0 : ℝ) T,ℝ × ℝ)).restrict
      {f | PlanarPathAlive R t f}).map (fun f => f t)) := by
  change (((Measure.dirac t).prod (P : Measure C(Icc (0 : ℝ) T,ℝ × ℝ))).restrict
    {w | PlanarPathAlive R w.1 w.2}).map (fun w => w.2 w.1) = _
  rw [Measure.dirac_prod, Measure.restrict_map (by fun_prop)
    (planarPathAlive_joint_isOpen R).measurableSet,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Actual Gaussian-chain positive defects imply domination of the same
continuous limit law at arbitrary limits of grid times. The explicit
vanishing-defect premise is analytic and remains separate from this
proved stochastic/topological passage. -/
theorem planarGaussian_limit_killed_domination_moving_grid
    (T : ℝ) (t : Icc (0 : ℝ) T) (R : ℝ)
    (d : ℕ → ℕ → PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (N n : ℕ → ℕ) (h : ℕ → ℝ) (hh : ∀ j, 0 < h j)
    (hn : ∀ j, n j ≤ N j) (htmem : ∀ j, (n j : ℝ)*h j ∈ Icc 0 T)
    (ht : Tendsto (fun j => (⟨(n j : ℝ)*h j,htmem j⟩ : Icc (0 : ℝ) T)) atTop (𝓝 t))
    (P : ProbabilityMeasure C(Icc (0 : ℝ) T,ℝ × ℝ))
    (hP : Tendsto (fun j => planarGaussianContinuousLaw (d j) μ₀ T (N j) (h j))
      atTop (𝓝 P))
    (q : ℕ → ℕ → ProbabilityMeasure (ℝ × ℝ)) (hq0 : ∀ j, q j 0 = μ₀)
    (qt : ProbabilityMeasure (ℝ × ℝ))
    (hqt : Tendsto (fun j => q j (n j)) atTop (𝓝 qt))
    (hdef : Tendsto (fun j => ∑ k ∈ Finset.range (n j),
      destinationKernelPositiveDefect (fun k => (d j k).kernel)
        (fun k => (q j k : Measure (ℝ × ℝ))) (fun _ => Metric.ball 0 R) k univ)
      atTop (𝓝 0)) :
    (((P : Measure C(Icc (0 : ℝ) T,ℝ × ℝ)).restrict
      {f | PlanarPathAlive R t f}).map (fun f => f t)) ≤ (qt : Measure (ℝ × ℝ)) := by
  let tj := fun j => (⟨(n j : ℝ)*h j,htmem j⟩ : Icc (0 : ℝ) T)
  let Pj := fun j => planarGaussianContinuousLaw (d j) μ₀ T (N j) (h j)
  rw [← planarTimeLiftLaw_killed_eq t P R]
  apply open_survival_law_domination_of_positive_defects (planarTimeLiftLaw t P)
    (fun j => planarTimeLiftLaw (tj j) (Pj j))
    (planarTimeLiftLaw_tendsto t tj ht P Pj hP) qt _ hqt
    {w | PlanarPathAlive R w.1 w.2} (planarPathAlive_joint_isOpen R)
    (fun w => w.2 w.1) (by fun_prop) _ hdef
  intro j
  rw [planarTimeLiftLaw_killed_eq]
  rw [show (((Pj j : Measure C(Icc (0 : ℝ) T,ℝ × ℝ)).restrict
    {f | PlanarPathAlive R (tj j) f}).map (fun f => f (tj j))) =
      planarGaussianKilledMarginal (d j) μ₀ (fun _ => Metric.ball 0 R) (n j) from
        planarGaussianContinuousLaw_killed_grid (d j) μ₀ T (N j) (n j) (hn j)
          (h j) (hh j) (htmem j) R]
  exact planarGaussianKilledMarginal_destination_excess_bound (d j) μ₀ (q j)
    (hq0 j) (fun _ => Metric.ball 0 R) (fun _ => Metric.isOpen_ball.measurableSet) (n j)

end
end LSV
