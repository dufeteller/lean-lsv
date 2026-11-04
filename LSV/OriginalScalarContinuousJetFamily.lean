import LSV.OriginalScalarAllOrdersFamily
import LSV.ScalarUniformLimitProperties

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Closed-cylinder compactness is applied to the original approximation
family. For each fixed torus, one subsequence works at every spatial order.
The limit is continuous, has genuine spatial derivatives in the open cell,
matching endpoint values, and a nonnegative zeroth member of mass one at
every time. No scalar solution or compactness assumption is an input.

These are fixed-index bounds. The occupation identification, time equation,
initial-density identification, smooth periodic extension and strict
positivity must still be proved before producing SmoothPeriodicScalarCurve. -/
theorem scalarRegularizations_continuous_jet (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let I := d.scalarWeakInput hT n lam hlam μ₀
    ∃ f : ℕ → (ScalarClosedCylinder I.T I.L →ᵇ ℝ), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ k, TendstoUniformly (fun m z => I.compactSmoothedJet k (σ m) z) (f k) atTop) ∧
      (∀ k, Continuous (I.extendScalarCylinder (f k))) ∧
      (∀ k t x, t∈Icc 0 I.T → x∈Ioo 0 I.L →
        HasDerivAt (fun y => I.extendScalarCylinder (f k) (t,y))
          (I.extendScalarCylinder (f (k+1)) (t,x)) x) ∧
      (∀ k t (ht : t∈Icc 0 I.T),
        f k (⟨t,ht⟩,⟨I.L,⟨I.hL.le,le_rfl⟩⟩)=f k (⟨t,ht⟩,⟨0,⟨le_rfl,I.hL.le⟩⟩)) ∧
      (∀ z, 0≤f 0 z) ∧
      (∀ t, t∈Icc 0 I.T → (∫ x in Icc 0 I.L, I.extendScalarCylinder (f 0) (t,x))=1) := by
  let I := d.scalarWeakInput hT n lam hlam μ₀
  obtain ⟨f,σ,hσ,hlim,hcont,hder⟩ := I.exists_continuous_scalar_jet
  exact ⟨f,σ,hσ,hlim,hcont,hder,
    fun k t ht => I.uniformScalarJet_endpoints k σ (f k) (hlim k) t ht,
    fun z => I.uniformScalarLimit_nonnegative σ (f 0) (hlim 0) z,
    fun t ht => I.uniformScalarLimit_mass σ (f 0) (hlim 0) t ht⟩

end OriginalLSVCoefficientValues
end
end LSV
