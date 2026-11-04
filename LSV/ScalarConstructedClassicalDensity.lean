import LSV.ScalarStrictPositivity

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A classical periodic density with all spatial derivatives. Its time
equation includes the one-sided endpoint derivatives. This records exactly
what is constructed below; it does not assert a smooth time extension. -/
structure ClassicalPeriodicScalarDensity (d : SmoothPeriodicScalarInput) where
  jet : ℕ → ℝ × ℝ → ℝ
  continuous : ∀ k, Continuous (jet k)
  periodic : ∀ k t, Function.Periodic (fun x => jet k (t,x)) d.L
  spatial : ∀ k t x, HasDerivAt (fun y => jet k (t,y)) (jet (k+1) (t,x)) x
  smooth_space : ∀ k t, ContDiff ℝ ∞ (fun x => jet k (t,x))
  time_equation : ∀ k t, t∈Icc 0 d.T → ∀ x,
    HasDerivWithinAt (fun s => jet k (s,x))
      ((scalarProductJet d.a jet (k+2) (t,x)+scalarProductJet d.a jet (k+1) (t,x))/2)
      (Icc 0 d.T) t
  positive : ∀ t∈Icc 0 d.T, ∀ x, 0<jet 0 (t,x)
  initial : ∀ x, jet 0 (0,x)=d.r x
  mass : ∀ t∈Icc 0 d.T, (∫ x in Icc 0 d.L, jet 0 (t,x))=1
  occupation : jet 0=ᵐ[d.scalarOccupationBase] d.weakDensity
  law : ∀ t∈Icc 0 d.T,
    Measure.map (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle))
      ((volume.restrict (Icc 0 d.L)).withDensity (fun x => ENNReal.ofReal (jet 0 (t,x))))=
        (d.weakLaw t : Measure UnitAddCircle)

namespace SmoothPeriodicScalarInput

/-- All properties come from the single common regularization limit.
In particular positivity, classical derivatives and the law identity are
conclusions, not additional data. -/
theorem exists_classical_scalar_density (d : SmoothPeriodicScalarInput) :
    Nonempty (ClassicalPeriodicScalarDensity d) := by
  obtain ⟨f,σ,hσ,hlim⟩ := d.compactSmoothedJets_common_uniform_limit
  let Q := fun k => d.periodicScalarExtension (f k)
  have he (t x : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
      Q 0 (t,x)=d.extendScalarCylinder (f 0) (t,x) :=
    d.periodicScalarExtension_eq_cell 0 σ (f 0) (hlim 0) t x ht hx
  refine ⟨{
    jet := Q
    continuous := fun k => d.periodicScalarExtension_continuous k σ (f k) (hlim k)
    periodic := fun k t => d.periodicScalarExtension_periodic (f k) t
    spatial := d.periodicScalarExtension_hasDerivAt f σ hlim
    smooth_space := d.periodicScalarExtension_smooth_space f σ hlim
    time_equation := fun k t ht x =>
      d.periodicScalarExtension_hasDerivWithinAt_time f σ hσ hlim k t x ht
    positive := d.periodicScalarExtension_positive f σ hσ hlim
    initial := d.periodicScalarExtension_initial f σ hσ hlim
    mass := ?_
    occupation := ?_
    law := ?_ }⟩
  · intro t ht
    rw [← d.uniformScalarLimit_mass σ (f 0) (hlim 0) t ht]
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Icc).mono (fun x hx => he t x ht hx)
  · have hq : Q 0=ᵐ[d.scalarOccupationBase] d.extendScalarCylinder (f 0) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with tx ht hx
      exact he tx.1 tx.2 ht hx
    exact hq.trans (d.uniformScalarLimit_ae_weakDensity σ hσ (f 0) (hlim 0))
  · intro t ht
    rw [← d.uniformScalarLimit_law_eq σ hσ (f 0) (hlim 0) t ht]
    congr 1
    apply withDensity_congr_ae
    exact (ae_restrict_mem measurableSet_Icc).mono (fun x hx => congrArg ENNReal.ofReal (he t x ht hx))

/-- A fixed selected classical density, constructed from primitive scalar
input only. The selection makes subsequent uses refer to the same object. -/
def classicalDensity (d : SmoothPeriodicScalarInput) : ClassicalPeriodicScalarDensity d :=
  Classical.choice d.exists_classical_scalar_density

end SmoothPeriodicScalarInput
end
end LSV
