import LSV.PeriodicCalibratedGeneratorExistence

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem normalizedTorusPoint_representative (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (z : UnitAddTorus (Fin 2)) :
    normalizedTorusPoint Lx Ly (torusRectangleRepresentative Lx Ly z)=z := by
  funext i
  fin_cases i <;> simp [normalizedTorusPoint,torusRectangleRepresentative,
    mul_div_cancel_left₀ _ (ne_of_gt hLx),mul_div_cancel_left₀ _ (ne_of_gt hLy)]

theorem normalizedTorusPoint_surjective (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    Function.Surjective (normalizedTorusPoint Lx Ly) :=
  fun z => ⟨torusRectangleRepresentative Lx Ly z,normalizedTorusPoint_representative Lx Ly hLx hLy z⟩

theorem torus_function_eq_of_lifts_eq (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (f h : UnitAddTorus (Fin 2) → ℝ)
    (he : ∀ z, f (normalizedTorusPoint Lx Ly z)=h (normalizedTorusPoint Lx Ly z)) : f=h := by
  funext z
  obtain ⟨w,rfl⟩ := normalizedTorusPoint_surjective Lx Ly hLx hLy z
  exact he w

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def torusFactorLaw (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) (t : ℝ) : ProbabilityMeasure UnitAddCircle :=
  ProbabilityMeasure.map (S.torusLawReal hg L t) (fun z : UnitAddTorus (Fin 2) => z 1)

theorem torusFactorLaw_continuous (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Continuous (S.torusFactorLaw hg L) :=
  (ProbabilityMeasure.continuous_map (continuous_apply 1)).comp (S.torusLawReal_continuous hg L)

theorem torusFactorLaw_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (h : UnitAddCircle → ℝ) (hh : Measurable h) :
    (∫ z, h z ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))=
      ∫ z, h (z 1) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) :=
  integral_map_of_stronglyMeasurable
    (show Measurable (fun z : UnitAddTorus (Fin 2) => z 1) from (continuous_apply 1).measurable)
    hh.stronglyMeasurable

theorem torusFactorLaw_initial (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    S.torusFactorLaw hg L 0=ProbabilityMeasure.map g.initialTorusLaw (fun z : UnitAddTorus (Fin 2) => z 1) := by
  unfold torusFactorLaw
  rw [S.torusLawReal_initial_eq hg L]

/-- All nonnegative scalar moments are the moments of the actual factor
marginal, without an integrability convention or an independent scalar law. -/
theorem torusFactorLaw_lintegral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (h : UnitAddCircle → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ z, h z ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))=
      ∫⁻ z, h (z 1) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) :=
  lintegral_map' hh.aemeasurable (show Measurable (fun z : UnitAddTorus (Fin 2) => z 1) from (continuous_apply 1).measurable).aemeasurable
end SelectedFiniteDensitySequence
end
end LSV
