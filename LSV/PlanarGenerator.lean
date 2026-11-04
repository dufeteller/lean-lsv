import LSV.PlanarCoefficientField
import LSV.DominatedOccupationExitBudget

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Derivatives cannot enlarge the closed support of a spatial test. -/
theorem spatialDifferentialJet_tsupport_subset (φ : ℝ×ℝ→ℝ) (i : Fin 5) :
    tsupport (spatialDifferentialJet φ i)⊆tsupport φ := by
  have hx (f : ℝ×ℝ→ℝ) : tsupport (partialX f)⊆tsupport f:=
    tsupport_fderiv_apply_subset ℝ (1,0)
  have hy (f : ℝ×ℝ→ℝ) : tsupport (partialY f)⊆tsupport f:=
    tsupport_fderiv_apply_subset ℝ (0,1)
  fin_cases i
  · exact hx φ
  · exact hy φ
  · exact (hx _).trans (hx φ)
  · exact (hy _).trans (hx φ)
  · exact (hy _).trans (hy φ)

namespace PlanarCoefficientField

/-- Drift and covariance entries in the order of the five differential jets.
The mixed entry has no factor one half. -/
def generatorVector (c : PlanarCoefficientField) : Fin 5→ℝ×(ℝ×ℝ)→ℝ :=
  ![c.drift 0,c.drift 1,fun w=>c.covariance 0 w/2,c.covariance 1,
    fun w=>c.covariance 2 w/2]

def generator (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ) : ℝ×(ℝ×ℝ)→ℝ :=
  spatialLinearGenerator c.generatorVector φ

theorem generatorVector_measurable (c : PlanarCoefficientField) (i : Fin 5) :
    Measurable (c.generatorVector i) := by
  fin_cases i
  · exact c.drift_measurable 0
  · exact c.drift_measurable 1
  · exact (c.covariance_measurable 0).div_const 2
  · exact c.covariance_measurable 1
  · exact (c.covariance_measurable 2).div_const 2

theorem generator_formula (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ)
    (w : ℝ×(ℝ×ℝ)) :
    c.generator φ w=c.drift 0 w*partialX φ w.2+c.drift 1 w*partialY φ w.2+
      c.covariance 0 w*partialX (partialX φ) w.2/2+
      c.covariance 1 w*partialY (partialX φ) w.2+
      c.covariance 2 w*partialY (partialY φ) w.2/2 := by
  simp only [generator,spatialLinearGenerator,generatorVector,spatialDifferentialJet,
    spatialTestJet,Fin.sum_univ_succ,Fin.isValue,Fin.sum_univ_zero,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring

theorem generator_measurable (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ)
    (hφ : ContDiff ℝ ∞ φ) : Measurable (c.generator φ) := by
  unfold generator spatialLinearGenerator
  apply Finset.measurable_sum
  intro i _
  exact ((spatialTestJet_smooth φ hφ i.succ).continuous.measurable.comp
    measurable_snd).mul (c.generatorVector_measurable i)

theorem generator_zero_of_notMem_tsupport (c : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) (hw : w.2∉tsupport φ) :
    c.generator φ w=0 := by
  unfold generator spatialLinearGenerator
  apply Finset.sum_eq_zero
  intro i _
  have he : spatialDifferentialJet φ i w.2=0:=image_eq_zero_of_notMem_tsupport
    (fun hz=>hw (spatialDifferentialJet_tsupport_subset φ i hz))
  exact mul_eq_zero.mpr (Or.inl he)

/-- Coefficients need only agree on the support of the test for the whole
generator to agree. This applies to real spatial derivatives, not formal jets. -/
theorem generator_eq_of_eq_on_tsupport (c e : PlanarCoefficientField)
    (φ : ℝ×ℝ→ℝ) (t : ℝ)
    (hd : ∀z∈tsupport φ,∀i,c.drift i (t,z)=e.drift i (t,z))
    (hc : ∀z∈tsupport φ,∀i,c.covariance i (t,z)=e.covariance i (t,z)) :
    ∀z,c.generator φ (t,z)=e.generator φ (t,z) := by
  intro z
  by_cases hz : z∈tsupport φ
  · simp only [generator_formula,hd z hz,hc z hz]
  · rw [c.generator_zero_of_notMem_tsupport φ (t,z) hz,
      e.generator_zero_of_notMem_tsupport φ (t,z) hz]

end PlanarCoefficientField
end
end LSV
