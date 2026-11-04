import LSV.ScalarContinuousLawIdentification
import LSV.ScalarBorelInverse

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem uniformScalarLimit_nonnegative_cell (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop)
    (t x : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
    0≤d.extendScalarCylinder f (t,x) := by
  rw [d.extendScalarCylinder_eq f t x ht hx]
  exact d.uniformScalarLimit_nonnegative σ f hlim _

/-- The exact probability law at every time is the projection of the
continuous candidate density on the physical cell. -/
theorem uniformScalarLimit_law_eq (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    Measure.map (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle))
      ((volume.restrict (Icc 0 d.L)).withDensity
        (fun x => ENNReal.ofReal (d.extendScalarCylinder f (t,x))))=
        (d.weakLaw t : Measure UnitAddCircle) := by
  have hc : Continuous (fun x => d.extendScalarCylinder f (t,x)) :=
    (d.extendScalarCylinder_continuous f).comp (continuous_const.prodMk continuous_id)
  have hp : ∀ᵐ x ∂volume.restrict (Icc 0 d.L), 0≤d.extendScalarCylinder f (t,x) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun x hx => d.uniformScalarLimit_nonnegative_cell σ f hlim t x ht hx)
  haveI : IsProbabilityMeasure ((volume.restrict (Icc 0 d.L)).withDensity
      (fun x => ENNReal.ofReal (d.extendScalarCylinder f (t,x)))) :=
    withDensity_probability _ _ hc.integrableOn_Icc hp (d.uniformScalarLimit_mass σ f hlim t ht)
  have hmap : Continuous (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle)) :=
    continuous_quotient_mk'.comp (continuous_id.div_const d.L)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  rw [integral_map_of_stronglyMeasurable hmap.measurable h.continuous.stronglyMeasurable,
    integral_withDensity_ofReal _ _ hc.aemeasurable hp]
  exact d.uniformScalarLimit_law_moment σ hσ f hlim h.toContinuousMap t ht

/-- Equality with the SAME weak occupation density, obtained from equality
of occupation measures and an almost-everywhere inverse of the circle map. -/
theorem uniformScalarLimit_ae_weakDensity (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop) :
    d.extendScalarCylinder f=ᵐ[d.scalarOccupationBase] d.weakDensity := by
  haveI : IsFiniteMeasure d.scalarOccupationBase := by unfold scalarOccupationBase; infer_instance
  let Q := d.extendScalarCylinder f
  have hc : Continuous Q := d.extendScalarCylinder_continuous f
  have hi : Integrable Q d.scalarOccupationBase :=
    continuous_rect_integrable d.T d.L (fun t x => Q (t,x)) hc
  have hn : ∀ᵐ tx ∂d.scalarOccupationBase, 0≤Q tx := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with tx ht hx
    exact d.uniformScalarLimit_nonnegative_cell σ f hlim tx.1 tx.2 ht hx
  let μ := d.scalarOccupationBase.withDensity (fun tx => ENNReal.ofReal (Q tx))
  haveI : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_ne_top
  have he : Measure.map d.scalarCirclePoint μ=d.scalarLawOccupation := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro a h
    let H := boundedTensor a h
    have hprod : Integrable (fun tx => Q tx*H (d.scalarCirclePoint tx)) d.scalarOccupationBase :=
      hi.mul_bdd (H.continuous.comp d.scalarCirclePoint_continuous).aestronglyMeasurable
        (ae_of_all _ (fun tx => H.norm_coe_le_norm _))
    have hleft := integral_map_of_stronglyMeasurable (μ := μ)
      d.scalarCirclePoint_continuous.measurable H.continuous.stronglyMeasurable
    have hright := Measure.integral_compProd (H.integrable d.scalarLawOccupation)
    change (∫ w, H w ∂Measure.map d.scalarCirclePoint μ)=∫ w, H w ∂d.scalarLawOccupation
    rw [hleft,integral_withDensity_ofReal _ _ hi.aemeasurable hn]
    change (∫ tx, Q tx*H (d.scalarCirclePoint tx)
      ∂(compactTimeMeasure d.T).prod (volume.restrict (Icc 0 d.L)))=
      ∫ w, H w ∂(compactTimeMeasure d.T).compProd (narrowContinuousKernel d.weakLaw d.weakLaw_continuous)
    rw [integral_prod _ hprod,hright]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change (∫ x in Icc 0 d.L, Q (t,x)*(a t*h ((x/d.L : ℝ) : UnitAddCircle)))=
      ∫ z, a t*h z ∂(d.weakLaw t : Measure UnitAddCircle)
    simp_rw [show ∀ x, Q (t,x)*(a t*h ((x/d.L : ℝ) : UnitAddCircle))=
      a t*(Q (t,x)*h ((x/d.L : ℝ) : UnitAddCircle)) by intro x; ring]
    rw [integral_const_mul,integral_const_mul]
    exact congrArg (fun u => a t*u) (d.uniformScalarLimit_law_moment σ hσ f hlim h.toContinuousMap t ht)
  rw [d.scalar_occupation_measure_eq] at he
  let G : ℝ × UnitAddCircle → ℝ × ℝ := fun w => (w.1,scalarCellRepresentative d.L w.2)
  have hG : Measurable G := measurable_fst.prodMk ((scalarCellRepresentative_measurable d.L).comp measurable_snd)
  have hinv : (G ∘ d.scalarCirclePoint)=ᵐ[d.scalarOccupationBase] id := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (scalarCellRepresentative_inverse_ae d.L d.hL)] with tx hx
    exact Prod.ext rfl hx
  exact density_ae_eq_of_map_eq d.scalarOccupationBase d.scalarCirclePoint G
    d.scalarCirclePoint_continuous.measurable hG hinv Q d.weakDensity
    hi.aemeasurable d.weakDensity_compact_integrable.aemeasurable hn d.weakDensity_compact_nonnegative he

end SmoothPeriodicScalarInput
end
end LSV
