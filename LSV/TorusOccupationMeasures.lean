import LSV.NarrowContinuousKernel

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

def boundedTensor {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X →ᵇ ℝ) (h : Y →ᵇ ℝ) : (X × Y) →ᵇ ℝ :=
  (f.compContinuous ⟨Prod.fst,continuous_fst⟩)*(h.compContinuous ⟨Prod.snd,continuous_snd⟩)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def occupationBase (S : SelectedFiniteDensitySequence g) : Measure (ℝ × (ℝ × ℝ)) :=
  (compactTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly)

theorem occupationBase_le : S.occupationBase ≤
    (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
  Measure.prod_mono Measure.restrict_le_self le_rfl

def densityOccupation (L : S.StrongDensityLimit) : Measure (ℝ × (ℝ × ℝ)) :=
  S.occupationBase.withDensity (fun w => ENNReal.ofReal (L.density w))

instance densityOccupation_finite (L : S.StrongDensityLimit) : IsFiniteMeasure (S.densityOccupation L) := by
  have hi := (L1.integrable_coeFn L.density).mono_measure S.occupationBase_le
  have hp := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp]
  exact ENNReal.ofReal_ne_top

def jointTorusPoint (S : SelectedFiniteDensitySequence g) (w : ℝ × (ℝ × ℝ)) : ℝ × UnitAddTorus (Fin 2) :=
  (w.1,normalizedTorusPoint g.initial.Lx g.initial.Ly w.2)

theorem jointTorusPoint_continuous : Continuous S.jointTorusPoint :=
  continuous_fst.prodMk ((normalizedTorusPoint_continuous _ _).comp continuous_snd)

def densityTorusOccupation (L : S.StrongDensityLimit) : Measure (ℝ × UnitAddTorus (Fin 2)) :=
  Measure.map S.jointTorusPoint (S.densityOccupation L)

instance densityTorusOccupation_finite (L : S.StrongDensityLimit) : IsFiniteMeasure (S.densityTorusOccupation L) := by
  unfold densityTorusOccupation
  infer_instance

def lawOccupation (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Measure (ℝ × UnitAddTorus (Fin 2)) :=
  (compactTimeMeasure g.T) ⊗ₘ narrowContinuousKernel (S.torusLawReal hg L) (S.torusLawReal_continuous hg L)

instance lawOccupation_finite (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    IsFiniteMeasure (S.lawOccupation hg L) := by
  unfold lawOccupation
  infer_instance
end SelectedFiniteDensitySequence
end
end LSV
