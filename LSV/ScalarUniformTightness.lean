import LSV.ScalarUniformMassRetention
import Mathlib.MeasureTheory.Measure.TightNormed

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput} (q : ClassicalPeriodicScalarDensity d)

/-- For the finitely many small tori, all laws are supported in their
centred cells at all times. No continuity or moment argument is needed. -/
theorem centeredLaw_tail_zero (t : ℝ) (ht : t∈Icc 0 d.T) (R : ℝ) (hR : d.L/2≤R) :
    (q.centeredLaw t ht : Measure ℝ) {x | R < |x|}=0 := by
  change Measure.map (fun x => x-d.L/2) (q.rectangleLaw t ht : Measure ℝ) {x | R < |x|}=0
  have hm : Measurable (fun x : ℝ => x-d.L/2) := measurable_id.sub_const _
  have hs : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [Measure.map_apply hm hs]
  apply measure_mono_null (t := (Icc 0 d.L)ᶜ)
  · intro x hx hcell
    have hbound : |x-d.L/2|≤d.L/2 := abs_le.mpr ⟨by linarith [hcell.1],by linarith [hcell.2]⟩
    exact (not_lt_of_ge (hbound.trans hR)) hx
  · apply withDensity_absolutelyContinuous (volume.restrict (Icc 0 d.L))
      (fun x => ENNReal.ofReal (q.jet 0 (t,x)))
    simp

end ClassicalPeriodicScalarDensity

namespace OriginalLSVCoefficientValues

/-- Uniform scalar tail bound for the actual approximating laws, including
ALL indices and ALL times in [0,T]. The radius may depend on the fixed
initial probability and tolerance. No integrability condition on that
probability is imposed. -/
theorem scalarCenteredLaw_uniform_tail (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℝ, 0<R ∧ ∀ n : ℕ, ∀ t : ℝ, ∀ ht : t∈Icc 0 d.T,
      (d.scalarCenteredLaw hT n lam hlam μ₀ t ht : Measure ℝ) {x | R < |x|}≤ENNReal.ofReal ε := by
  obtain ⟨m,hm⟩ := d.scalarCenteredLaw_eventual_mass_retention hT lam hlam μ₀ ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  let R := max (2*((m:ℝ)+1)) (driftTorusRadius N)
  refine ⟨R,lt_of_lt_of_le (by positivity : 0<2*((m:ℝ)+1)) (le_max_left _ _),?_⟩
  intro n t ht
  by_cases hn : N≤n
  · have htail := scalarTightnessCutoff_tail (d.scalarCenteredLaw hT n lam hlam μ₀ t ht) m
    have he := hN n hn t ht
    have hsub : {x : ℝ | R < |x|}⊆{x | 2*((m:ℝ)+1) < |x|} := by
      intro x hx
      change R < |x| at hx
      change 2*((m:ℝ)+1) < |x|
      exact lt_of_le_of_lt (le_max_left _ _) hx
    exact (measure_mono hsub).trans
        (htail.trans (ENNReal.ofReal_le_ofReal he))
  · have hbound : (d.scalarWeakInput hT n lam hlam μ₀).L/2≤R := by
      have hn' : (n:ℝ)≤(N:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
      apply le_trans (b := driftTorusRadius N) _ (le_max_right _ _)
      change (2*driftTorusRadius n)/2≤driftTorusRadius N
      dsimp only [driftTorusRadius]
      linarith
    change ((d.scalarClassicalDensity hT n lam hlam μ₀).centeredLaw t ht : Measure ℝ) {x | R < |x|}≤_
    rw [(d.scalarClassicalDensity hT n lam hlam μ₀).centeredLaw_tail_zero t ht R hbound]
    positivity

/-- Tightness of the whole family indexed jointly by approximation and
time. This is the standard mathlib predicate, not a new interface assuming
the desired tail bound. -/
theorem scalarCenteredLaw_isTight (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    IsTightMeasureSet (Set.range (fun nt : ℕ × Icc (0:ℝ) d.T =>
      (d.scalarCenteredLaw hT nt.1 lam hlam μ₀ nt.2 nt.2.property : Measure ℝ))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε=⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => htop ▸ le_top⟩
  obtain ⟨R,hR,hbound⟩ := d.scalarCenteredLaw_uniform_tail hT lam hlam μ₀ ε.toReal
    (ENNReal.toReal_pos hε.ne' htop)
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  rintro _ ⟨⟨n,t⟩,rfl⟩
  have he : (Icc (-R) R)ᶜ={x : ℝ | R < |x|} := by
    ext x
    simp only [mem_compl_iff,mem_Icc,mem_ofPred_eq,← abs_le,not_le]
  rw [he]
  exact (hbound n t t.property).trans_eq (ENNReal.ofReal_toReal htop)

/-- Equivalent uniform-tail formulation as the radius tends to infinity. -/
theorem scalarCenteredLaw_uniform_tail_tendsto (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Tendsto (fun R : ℝ => ⨆ nt : ℕ × Icc (0:ℝ) d.T,
      (d.scalarCenteredLaw hT nt.1 lam hlam μ₀ nt.2 nt.2.property : Measure ℝ) {x | R < |x|})
      atTop (𝓝 0) := by
  have h := tendsto_measure_norm_gt_of_isTightMeasureSet
    (d.scalarCenteredLaw_isTight hT lam hlam μ₀)
  simpa only [iSup_range,Real.norm_eq_abs] using h

end OriginalLSVCoefficientValues
end
end LSV
