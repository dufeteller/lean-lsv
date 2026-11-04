import LSV.ActualConditionalEntropyLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualSampledMarginalBounds

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Vitali applies to the SAME actual density limit. The square moment is
proved from Fisher in density_square_uniform_budget, not supplied here. -/
theorem actual_conditional_entropy_L1 (L : S.StrongDensityLimit) :
    let μ := activeJointMeasure g.T g.initial.Lx g.initial.Ly
    let p := g.limitAssociatedDensity L.density
    Integrable (fun w => p w*Real.log (p w/g.q w.1)) μ ∧
      Tendsto (fun n => ∫ w,
        |S.associatedDensity (L.index n) w*Real.log (S.associatedDensity (L.index n) w/g.sampledMarginal (L.index n+1) w.1)-
          p w*Real.log (p w/g.q w.1)| ∂μ) atTop (𝓝 0) := by
  let μ := activeJointMeasure g.T g.initial.Lx g.initial.Ly
  let p := g.limitAssociatedDensity L.density
  obtain ⟨C,hC,hb⟩ := S.density_square_uniform_budget
  have hi (n : ℕ) : Integrable (S.associatedDensity (L.index n)) μ :=
    active_cylinder_integrable _ _ _ _ (S.density_integrable _)
  have hpi : Integrable p μ := active_cylinder_integrable _ _ _ _ (L1.integrable_coeFn L.density)
  have hsq (n : ℕ) : Integrable (fun w => (S.associatedDensity (L.index n) w)^2) μ :=
    active_cylinder_integrable _ _ _ _ (hb _).1
  have hbound (n : ℕ) : (∫ w, (S.associatedDensity (L.index n) w)^2 ∂μ)≤C := by
    have hm := measurePreserving_prodAssoc (activeTimeMeasure g.T)
      (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
    have he := hm.integral_comp' (fun w : ℝ × (ℝ × ℝ) => (S.density (L.index n) w)^2)
    change (∫ w, (S.associatedDensity (L.index n) w)^2 ∂μ)=_ at he
    rw [he]
    exact (integral_mono_measure
      (Measure.prod_mono Measure.restrict_le_self (le_refl (rectangleMeasure g.initial.Lx g.initial.Ly)))
      (ae_of_all _ (fun _ => sq_nonneg _)) (hb _).1).trans (hb _).2
  have hpos (n : ℕ) : ∀ᵐ w ∂μ, 0≤S.associatedDensity (L.index n) w :=
    ae_of_all _ (fun w => S.density_nonnegative _ _)
  have hconv := active_cylinder_L1_tendsto g.T g.initial.Lx g.initial.Ly
    (fun n => S.density (L.index n)) L.density (fun n => S.density_integrable _)
    (L1.integrable_coeFn L.density) (S.density_limit_L1_integral _ _ L.strong)
  obtain ⟨lo,up,hlo,hqb⟩ := g.sampledMarginal_positive_active_bounds
  have hqn (n : ℕ) : AEStronglyMeasurable
      (fun w : (ℝ × ℝ) × ℝ => g.sampledMarginal (L.index n+1) w.1) μ := by
    have hq := g.sampledMarginal_integrable (L.index n+1) (Nat.succ_pos _) (L.index n)
      (diagonalPenalty (L.index n)) (S.trajectory (L.index n))
    have hqi : Integrable (g.sampledMarginal (L.index n+1)) (activePriceMeasure g.T g.initial.Lx) := hq.mono_measure (Measure.prod_mono Measure.restrict_le_self
      (le_refl (volume.restrict (Icc 0 g.initial.Lx))))
    exact hqi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hqa : ∀ᵐ w ∂μ, Tendsto (fun n => g.sampledMarginal (L.index n+1) w.1) atTop (𝓝 (g.q w.1)) :=
    g.sampledMarginal_active_ae_tendsto.mono (fun w hw => hw.comp L.strict_index.tendsto_atTop)
  exact conditional_entropy_from_strong_density
    (fun n => S.associatedDensity (L.index n))
    (fun n w => g.sampledMarginal (L.index n+1) w.1) p (fun w => g.q w.1)
    C lo up hi hpi hsq hC hbound hpos hconv hqn
    (g.continuous_q.measurable.comp measurable_fst).aestronglyMeasurable
    hlo (fun n => hqb (L.index n)) hqa
end ClassicalSelectedFiniteDensitySequence

end
end LSV
