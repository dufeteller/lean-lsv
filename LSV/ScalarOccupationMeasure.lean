import LSV.ScalarConstructedOccupation

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

def scalarOccupationBase (d : SmoothPeriodicScalarInput) : Measure (ℝ × ℝ) :=
  (compactTimeMeasure d.T).prod (volume.restrict (Icc 0 d.L))

theorem weakDensity_compact_integrable (d : SmoothPeriodicScalarInput) :
    Integrable d.weakDensity d.scalarOccupationBase :=
  d.weakDensity_integrable.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

theorem weakDensity_compact_nonnegative (d : SmoothPeriodicScalarInput) :
    ∀ᵐ ty ∂d.scalarOccupationBase, 0≤d.weakDensity ty :=
  d.weakDensity_nonnegative.filter_mono (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))

def scalarDensityOccupation (d : SmoothPeriodicScalarInput) : Measure (ℝ × ℝ) :=
  d.scalarOccupationBase.withDensity (fun ty => ENNReal.ofReal (d.weakDensity ty))

instance scalarDensityOccupation_finite (d : SmoothPeriodicScalarInput) :
    IsFiniteMeasure d.scalarDensityOccupation := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal d.weakDensity_compact_integrable d.weakDensity_compact_nonnegative]
  exact ENNReal.ofReal_ne_top

def scalarCirclePoint (d : SmoothPeriodicScalarInput) (ty : ℝ × ℝ) : ℝ × UnitAddCircle :=
  (ty.1,((ty.2/d.L : ℝ) : UnitAddCircle))

theorem scalarCirclePoint_continuous (d : SmoothPeriodicScalarInput) : Continuous d.scalarCirclePoint :=
  continuous_fst.prodMk (continuous_quotient_mk'.comp (continuous_snd.div_const d.L))

def scalarCircleOccupation (d : SmoothPeriodicScalarInput) : Measure (ℝ × UnitAddCircle) :=
  Measure.map d.scalarCirclePoint d.scalarDensityOccupation

instance scalarCircleOccupation_finite (d : SmoothPeriodicScalarInput) :
    IsFiniteMeasure d.scalarCircleOccupation := by unfold scalarCircleOccupation; infer_instance

def scalarLawOccupation (d : SmoothPeriodicScalarInput) : Measure (ℝ × UnitAddCircle) :=
  (compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel d.weakLaw d.weakLaw_continuous

instance scalarLawOccupation_finite (d : SmoothPeriodicScalarInput) :
    IsFiniteMeasure d.scalarLawOccupation := by unfold scalarLawOccupation; infer_instance

/-- Equality of occupation MEASURES. It avoids an unjustified common null set
for uncountably many testwise identities and permits arbitrary Borel tests. -/
theorem scalar_occupation_measure_eq (d : SmoothPeriodicScalarInput) :
    d.scalarLawOccupation=d.scalarCircleOccupation := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f h
  let H := boundedTensor f h
  have hl : (∫ w, f w.1*h w.2 ∂d.scalarLawOccupation)=
      ∫ t, f t*(∫ z, h z ∂(d.weakLaw t : Measure UnitAddCircle)) ∂compactTimeMeasure d.T := by
    have he := Measure.integral_compProd (H.integrable d.scalarLawOccupation)
    change (∫ w, f w.1*h w.2 ∂d.scalarLawOccupation)=_
    refine he.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ (fun t => integral_const_mul (f t) _)
  have hr : (∫ w, f w.1*h w.2 ∂d.scalarCircleOccupation)=
      ∫ t, f t*(∫ y in Icc 0 d.L, d.weakDensity (t,y)*h ((y/d.L : ℝ) : UnitAddCircle))
        ∂compactTimeMeasure d.T := by
    have he := integral_map_of_stronglyMeasurable (μ := d.scalarDensityOccupation)
      d.scalarCirclePoint_continuous.measurable H.continuous.stronglyMeasurable
    have hw := integral_withDensity_ofReal d.scalarOccupationBase d.weakDensity
      d.weakDensity_compact_integrable.aemeasurable d.weakDensity_compact_nonnegative
      (fun ty => H (d.scalarCirclePoint ty))
    let J := H.compContinuous ⟨d.scalarCirclePoint,d.scalarCirclePoint_continuous⟩
    have hi := d.weakDensity_compact_integrable.mul_bdd J.continuous.aestronglyMeasurable
      (ae_of_all _ (fun ty => J.norm_coe_le_norm ty))
    refine he.trans (hw.trans ((integral_prod _ hi).trans ?_))
    apply integral_congr_ae
    refine ae_of_all _ (fun t => ?_)
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by
      change d.weakDensity (t,y)*(f t*h ((y/d.L : ℝ) : UnitAddCircle))=
        f t*(d.weakDensity (t,y)*h ((y/d.L : ℝ) : UnitAddCircle))
      ring)
  rw [hl,hr]
  apply integral_congr_ae
  filter_upwards [d.weakLaw_occupation_moments h.toContinuousMap] with t ht
  exact congrArg (fun u => f t*u) ht

theorem scalar_occupation_integral_transfer (d : SmoothPeriodicScalarInput)
    (F : ℝ × UnitAddCircle → ℝ) (hF : Measurable F) :
    (∫ w, F w ∂d.scalarLawOccupation)=
      ∫ ty, d.weakDensity ty*F (d.scalarCirclePoint ty) ∂d.scalarOccupationBase := by
  rw [d.scalar_occupation_measure_eq]
  have he := integral_map_of_stronglyMeasurable (μ := d.scalarDensityOccupation)
    d.scalarCirclePoint_continuous.measurable hF.stronglyMeasurable
  exact he.trans (integral_withDensity_ofReal d.scalarOccupationBase d.weakDensity
    d.weakDensity_compact_integrable.aemeasurable d.weakDensity_compact_nonnegative _)

theorem scalar_occupation_integrable_iff (d : SmoothPeriodicScalarInput)
    (F : ℝ × UnitAddCircle → ℝ) (hF : Measurable F) :
    Integrable F d.scalarLawOccupation ↔
      Integrable (fun ty => d.weakDensity ty*F (d.scalarCirclePoint ty)) d.scalarOccupationBase := by
  rw [d.scalar_occupation_measure_eq]
  have hmap := integrable_map_measure (μ := d.scalarDensityOccupation)
    hF.stronglyMeasurable.aestronglyMeasurable d.scalarCirclePoint_continuous.measurable.aemeasurable
  refine hmap.trans ?_
  have hw := integrable_withDensity_iff_integrable_smul₀'
    d.weakDensity_compact_integrable.aemeasurable.ennreal_ofReal
    (ae_of_all d.scalarOccupationBase (fun _ => ENNReal.ofReal_lt_top))
    (g := F ∘ d.scalarCirclePoint)
  refine hw.trans (integrable_congr ?_)
  filter_upwards [d.weakDensity_compact_nonnegative] with ty ht
  simp only [ENNReal.toReal_ofReal ht,smul_eq_mul,Function.comp_apply]

theorem scalar_timeLaw_integral_transfer (d : SmoothPeriodicScalarInput)
    (F : ℝ × UnitAddCircle → ℝ) (hF : Measurable F)
    (hi : Integrable (fun ty => d.weakDensity ty*F (d.scalarCirclePoint ty)) d.scalarOccupationBase) :
    (∫ t, ∫ z, F (t,z) ∂(d.weakLaw t : Measure UnitAddCircle) ∂compactTimeMeasure d.T)=
      ∫ ty, d.weakDensity ty*F (d.scalarCirclePoint ty) ∂d.scalarOccupationBase := by
  have he := Measure.integral_compProd ((d.scalar_occupation_integrable_iff F hF).mpr hi)
  exact he.symm.trans (d.scalar_occupation_integral_transfer F hF)

end SmoothPeriodicScalarInput
end
end LSV
