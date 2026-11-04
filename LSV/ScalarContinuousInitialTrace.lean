import LSV.ScalarContinuousDensityIdentification
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem weakLaw_initial_density (d : SmoothPeriodicScalarInput) :
    Measure.map (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle))
      ((volume.restrict (Icc 0 d.L)).withDensity (fun x => ENNReal.ofReal (d.r x)))=
      (d.weakLaw 0 : Measure UnitAddCircle) := by
  have hn : ∀ᵐ x ∂volume.restrict (Icc 0 d.L), 0≤d.r x := ae_of_all _ (fun x => (d.positive_r x).le)
  haveI : IsProbabilityMeasure ((volume.restrict (Icc 0 d.L)).withDensity
      (fun x => ENNReal.ofReal (d.r x))) :=
    withDensity_probability _ _ d.smooth_r.continuous.integrableOn_Icc hn d.mass_r
  have hmap : Continuous (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle)) :=
    continuous_quotient_mk'.comp (continuous_id.div_const d.L)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  rw [integral_map_of_stronglyMeasurable hmap.measurable h.continuous.stronglyMeasurable,
    integral_withDensity_ofReal _ _ d.smooth_r.continuous.aemeasurable hn]
  exact (d.weakLaw_initial h.toContinuousMap).symm

/-- Exact initial density, pointwise on the CLOSED physical cell. The
initial value is deduced from the law, not postulated for the uniform limit. -/
theorem uniformScalarLimit_initial (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop)
    (x : ℝ) (hx : x∈Icc 0 d.L) : d.extendScalarCylinder f (0,x)=d.r x := by
  have h0 : (0:ℝ)∈Icc 0 d.T := ⟨le_rfl,d.hT.le⟩
  have hc : Continuous (fun y => d.extendScalarCylinder f (0,y)) :=
    (d.extendScalarCylinder_continuous f).comp (continuous_const.prodMk continuous_id)
  have hmap : Continuous (fun y : ℝ => ((y/d.L : ℝ) : UnitAddCircle)) :=
    continuous_quotient_mk'.comp (continuous_id.div_const d.L)
  have he := (d.uniformScalarLimit_law_eq σ hσ f hlim 0 h0).trans d.weakLaw_initial_density.symm
  have hae := density_ae_eq_of_map_eq (volume.restrict (Icc 0 d.L))
    (fun y : ℝ => ((y/d.L : ℝ) : UnitAddCircle)) (scalarCellRepresentative d.L)
    hmap.measurable (scalarCellRepresentative_measurable d.L)
    (scalarCellRepresentative_inverse_ae d.L d.hL)
    (fun y => d.extendScalarCylinder f (0,y)) d.r hc.aemeasurable d.smooth_r.continuous.aemeasurable
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy =>
      d.uniformScalarLimit_nonnegative_cell σ f hlim 0 y h0 hy))
    (ae_of_all _ (fun y => (d.positive_r y).le)) he
  exact Measure.eqOn_Icc_of_ae_eq volume d.hL.ne hae hc.continuousOn d.smooth_r.continuous.continuousOn hx

end SmoothPeriodicScalarInput
end
end LSV
