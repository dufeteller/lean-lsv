import LSV.ActiveCylinderLimits

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Transfer of an actual almost-everywhere fact through restriction and
reassociation; this does not add a fact about a limiting density. -/
theorem active_cylinder_ae (T Lx Ly : ℝ) (P : ℝ × (ℝ × ℝ) → Prop)
    (hP : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)), P w) :
    ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure T Lx Ly, P (w.1.1,(w.1.2,w.2)) := by
  have hle : (activeTimeMeasure T).prod (rectangleMeasure Lx Ly) ≤
      (volume : Measure ℝ).prod (rectangleMeasure Lx Ly) := Measure.prod_mono Measure.restrict_le_self (le_refl _)
  have hr := hP.filter_mono (ae_mono hle)
  exact (measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))).quasiMeasurePreserving.ae hr

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

def gridVarianceCoefficient (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).V z) t

theorem gridVarianceDensity_product (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) :
    s.gridVarianceDensity t z=s.gridVarianceCoefficient t z*s.gridDensity t z := by
  by_cases ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
    unfold gridVarianceDensity gridVarianceCoefficient gridDensity
    simp_rw [finiteCellStep_on_cell g.tau g.positive_tau _ i t hi]
  · unfold gridVarianceDensity gridVarianceCoefficient gridDensity
    simp_rw [finiteCellStep_outside g.tau g.positive_tau.le _ t ht]
    simp

theorem gridVarianceCoefficient_positive (s : g.FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ)
    (ht : t ∈ Ioc 0 ((N:ℝ)*g.tau)) : 0 < s.gridVarianceCoefficient t z := by
  obtain ⟨i,hi⟩ := gridTimeCell_cover g.tau t ht
  unfold gridVarianceCoefficient
  rw [finiteCellStep_on_cell g.tau g.positive_tau _ i t hi]
  exact (s.D i.succ).pV z
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
