import LSV.PlanarGaussianKilledLawMovingTime
import LSV.PlanarKilledOccupation
import LSV.PlanarEulerGridTimes
import LSV.Classical.WholeSpaceGaussianPathLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The complete positive-defect budget of the actual localized Euler
kernels, compared with the unlocalized smoothed curve on the same grid.
The measure subtraction is its positive Hahn part. -/
def localizedGaussianEulerDestinationDefectSum (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m : ℕ) (R : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n+1), destinationKernelPositiveDefect
    (fun k=>((C.localizedGaussianField H ε m).eulerStep
      ((k:ℝ)*planarEulerMesh d.T n) (planarEulerMesh d.T n)).kernel)
    (fun k=>(C.timeGaussianLaw ε ((k:ℝ)*planarEulerMesh d.T n) : Measure (ℝ×ℝ)))
    (fun _=>Metric.ball 0 R) k univ

/-- Vanishing true positive defects imply domination of the killed
marginals of the SAME Euler path limit by the actual smoothed curve, at
every time. The analytic defect premise is explicit and is not established
by this theorem. No observation grids, reference laws, or their convergence
are supplied separately. -/
theorem localizedGaussianEuler_killed_comparison_of_defects
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (m : ℕ) (R : ℝ)
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hP : Tendsto (fun j=>C.localizedGaussianEulerContinuousLaw H ε m (σ j))
      atTop (𝓝 P))
    (hdef : Tendsto (fun j=>C.localizedGaussianEulerDestinationDefectSum H ε m R (σ j))
      atTop (𝓝 0)) :
    ∀t : Icc (0:ℝ) d.T,
      planarKilledLaw d.T P R t≤(C.timeGaussianLaw ε t : Measure (ℝ×ℝ)) := by
  intro t
  let steps : ℕ→ℕ→PlanarGaussianStep := fun j k=>(C.localizedGaussianField H ε m).eulerStep
    ((k:ℝ)*planarEulerMesh d.T (σ j)) (planarEulerMesh d.T (σ j))
  let q : ℕ→ℕ→ProbabilityMeasure (ℝ×ℝ) := fun j k=>C.timeGaussianLaw ε ((k:ℝ)*planarEulerMesh d.T (σ j))
  let nj : ℕ→ℕ := fun j=>planarEulerRightIndex d.T (σ j) t
  have hn (j : ℕ) : nj j≤σ j+1 := (planarEulerRightIndex_bounds d.T hT (σ j) t).1
  have htmem (j : ℕ) : (nj j:ℝ)*planarEulerMesh d.T (σ j)∈Icc 0 d.T :=
    (planarEulerRightTime d.T hT (σ j) t).property
  have ht : Tendsto (fun j=>planarEulerRightTime d.T hT (σ j) t) atTop (𝓝 t) :=
    (planarEulerRightTime_tendsto d.T hT t).comp hσ.tendsto_atTop
  have hqt : Tendsto (fun j=>q j (nj j)) atTop (𝓝 (C.timeGaussianLaw ε t)) := by
    exact ((C.timeGaussianLaw_continuous ε).tendsto t).comp
      (continuous_subtype_val.tendsto t |>.comp ht)
  have hpdef : Tendsto (fun j=>∑ k ∈ Finset.range (nj j),
      destinationKernelPositiveDefect (fun k=>(steps j k).kernel)
        (fun k=>(q j k : Measure (ℝ×ℝ))) (fun _=>Metric.ball 0 R) k univ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdef (fun j=>bot_le)
    intro j
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hn j))
      (fun k hk hk'=>bot_le)
  exact planarGaussian_limit_killed_domination_moving_grid d.T t R steps
    (C.timeGaussianLaw ε 0) (fun j=>σ j+1) nj (fun j=>planarEulerMesh d.T (σ j))
    (fun j=>planarEulerMesh_pos d.T hT (σ j)) hn htmem ht P hP q
    (fun j=>by simp [q]) (C.timeGaussianLaw ε t) hqt hpdef

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
