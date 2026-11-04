import LSV.ScalarDifferentialSpan

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

inductive ScalarWeakDirection
  | time
  | space

def HasScalarDirectionalWeakDerivative (T L : ℝ) (i : ScalarWeakDirection)
    (f g : ℝ × ℝ → ℝ) : Prop :=
  match i with
  | .time => HasScalarPeriodicWeakTimeDerivative T L f g
  | .space => HasScalarPeriodicWeakDerivative T L f g

namespace ScalarDifferentialSpan
variable {d : SmoothPeriodicScalarInput} {f : ℝ × ℝ → ℝ}

theorem exists_directional_derivative (h : ScalarDifferentialSpan d f) (i : ScalarWeakDirection) :
    ∃ g, ScalarDifferentialSpan d g ∧ HasScalarDirectionalWeakDerivative d.T d.L i f g := by
  cases i with
  | time => exact h.exists_time_derivative
  | space => exact h.exists_space_derivative

end ScalarDifferentialSpan

namespace SmoothPeriodicScalarInput

/-- A chosen derivative and its membership in the generated class. -/
def differentiateWeakSpan (d : SmoothPeriodicScalarInput) (i : ScalarWeakDirection)
    (f : {f : ℝ × ℝ → ℝ // ScalarDifferentialSpan d f}) :
    {g : ℝ × ℝ → ℝ // ScalarDifferentialSpan d g} :=
  ⟨(f.property.exists_directional_derivative i).choose,
    (f.property.exists_directional_derivative i).choose_spec.1⟩

theorem differentiateWeakSpan_spec (d : SmoothPeriodicScalarInput) (i : ScalarWeakDirection)
    (f : {f : ℝ × ℝ → ℝ // ScalarDifferentialSpan d f}) :
    HasScalarDirectionalWeakDerivative d.T d.L i f.val (d.differentiateWeakSpan i f).val :=
  (f.property.exists_directional_derivative i).choose_spec.2

/-- Each word specifies successive weak derivatives; the new head is the
outermost derivative. All words start at the SAME constructed density. -/
def mixedWeakJet (d : SmoothPeriodicScalarInput) :
    List ScalarWeakDirection → {f : ℝ × ℝ → ℝ // ScalarDifferentialSpan d f}
  | [] => ⟨d.weakDensity,by
      rw [← d.spatialWeakDerivative_zero]
      exact ScalarDifferentialSpan.derivative 0⟩
  | i::w => d.differentiateWeakSpan i (d.mixedWeakJet w)

def mixedWeakDerivative (d : SmoothPeriodicScalarInput) (w : List ScalarWeakDirection) : ℝ × ℝ → ℝ :=
  (d.mixedWeakJet w).val

theorem mixedWeakDerivative_nil (d : SmoothPeriodicScalarInput) :
    d.mixedWeakDerivative []=d.weakDensity := rfl

theorem mixedWeakDerivative_derivative (d : SmoothPeriodicScalarInput)
    (i : ScalarWeakDirection) (w : List ScalarWeakDirection) :
    HasScalarDirectionalWeakDerivative d.T d.L i (d.mixedWeakDerivative w)
      (d.mixedWeakDerivative (i::w)) :=
  d.differentiateWeakSpan_spec i (d.mixedWeakJet w)

theorem mixedWeakDerivative_square (d : SmoothPeriodicScalarInput) (w : List ScalarWeakDirection) :
    Integrable (fun tx => (d.mixedWeakDerivative w tx)^2) (activePriceMeasure d.T d.L) :=
  (d.mixedWeakJet w).property.square

/-- All finite weak space/time derivatives in L2, constructed from primitive
smooth periodic data. Each derivative is linked by its weak identity to the
preceding one. No existence of a smooth representative is presumed.
Different words representing the same mixed multi-index need only agree
almost everywhere; no pointwise equality of those chosen versions is claimed. -/
theorem weakDensity_all_mixed_orders (d : SmoothPeriodicScalarInput) :
    ∃ F : List ScalarWeakDirection → ℝ × ℝ → ℝ,
      F []=d.weakDensity ∧
      (∀ i w, HasScalarDirectionalWeakDerivative d.T d.L i (F w) (F (i::w))) ∧
      (∀ w, Integrable (fun tx => (F w tx)^2) (activePriceMeasure d.T d.L)) :=
  ⟨d.mixedWeakDerivative,d.mixedWeakDerivative_nil,d.mixedWeakDerivative_derivative,
    d.mixedWeakDerivative_square⟩

end SmoothPeriodicScalarInput
end
end LSV
