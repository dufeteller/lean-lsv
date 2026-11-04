import LSV.PlanarGaussianKilledLawPortmanteau
import LSV.PlanarPathExitGrid

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- A surviving marginal of the actual polygonal law is exactly the
surviving marginal of the actual Gaussian chain at a grid time. Convexity
of the ball supplies the full path event, not merely the grid samples. -/
theorem planarGaussianContinuousLaw_killed_grid
    (d : ℕ → PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (T : ℝ) (N n : ℕ) (hn : n ≤ N) (h : ℝ) (hh : 0 < h)
    (ht : (n : ℝ)*h ∈ Icc 0 T) (R : ℝ) :
    (((planarGaussianContinuousLaw d μ₀ T N h :
        Measure C(Icc (0 : ℝ) T,ℝ × ℝ)).restrict
      {f | PlanarPathAlive R ⟨(n : ℝ)*h,ht⟩ f}).map
        (fun f => f ⟨(n : ℝ)*h,ht⟩)) =
      planarGaussianKilledMarginal d μ₀ (fun _ => Metric.ball 0 R) n := by
  have hS := planarPathAlive_measurableSet R (⟨(n : ℝ)*h,ht⟩ : Icc (0 : ℝ) T)
  have hpoly := (planarPolygonalPath_continuous T N h).measurable
  change (((planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ)).map
    (planarPolygonalPath T N h)).restrict _).map _ = _
  rw [Measure.restrict_map hpoly hS,
    Measure.map_map (ContinuousMap.measurable_eval _) hpoly]
  have hpre : planarPolygonalPath T N h ⁻¹'
      {f | PlanarPathAlive R ⟨(n : ℝ)*h,ht⟩ f} =
      planarGaussianGridAlive (fun _ => Metric.ball 0 R) n := by
    ext z
    simpa only [mem_preimage, mem_ofPred_eq, planarGaussianGridAlive,
      Metric.mem_ball, dist_zero_right] using
      planarPolygonalPath_alive_grid T N n hn h hh z ht R
  rw [hpre]
  unfold planarGaussianKilledMarginal
  congr 1
  funext z
  exact planarPolygonalPath_grid T N n hn h hh.ne' z ht

/-- At a common grid time along the same path laws, the true Gaussian
chain comparison and Portmanteau give a continuous surviving-law comparison.
The only unclosed analytic premise here is the explicitly written sum of
positive destination defects tending to zero. No law identification,
non-explosion statement, or killed-law domination is an input. -/
theorem planarGaussian_limit_killed_domination_of_destination_defects
    (T : ℝ) (t : Icc (0 : ℝ) T) (R : ℝ)
    (d : ℕ → ℕ → PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (N n : ℕ → ℕ) (h : ℕ → ℝ) (hh : ∀ j, 0 < h j)
    (hn : ∀ j, n j ≤ N j) (ht : ∀ j, (n j : ℝ)*h j = t.val)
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
  apply open_survival_law_domination_of_positive_defects P _ hP qt _ hqt
    {f | PlanarPathAlive R t f} (planarPathAlive_isOpen R t)
    (fun f => f t) (by fun_prop) _ hdef
  intro j
  have hmem : (n j : ℝ)*h j ∈ Icc 0 T := by rw [ht j]; exact t.property
  have he : (⟨(n j : ℝ)*h j,hmem⟩ : Icc (0 : ℝ) T) = t := Subtype.ext (ht j)
  have hg := planarGaussianContinuousLaw_killed_grid (d j) μ₀ T (N j) (n j)
    (hn j) (h j) (hh j) hmem R
  rw [he] at hg
  rw [hg]
  exact planarGaussianKilledMarginal_destination_excess_bound (d j) μ₀ (q j)
    (hq0 j) (fun _ => Metric.ball 0 R) (fun _ => Metric.isOpen_ball.measurableSet) (n j)

end
end LSV
