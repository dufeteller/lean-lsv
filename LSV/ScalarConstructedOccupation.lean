import LSV.ScalarWeakConstruction
import LSV.LastCoordinateMarginal
import LSV.ActualDensitySpatialWeakDerivatives
import LSV.ActualMomentEvolution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- A fixed choice of the already proved finite construction, from primitive
data alone. All following scalar objects use this same choice. -/
def selectedSequence (d : SmoothPeriodicScalarInput) :
    SelectedFiniteDensitySequence d.auxiliaryCurve :=
  Classical.choice (d.auxiliaryCurve.selected_density_sequence_exists d.auxiliaryProfile)

def selectedLimit (d : SmoothPeriodicScalarInput) : d.selectedSequence.StrongDensityLimit :=
  Classical.choice (d.selectedSequence.strong_density_limit_exists d.auxiliaryProfile)

def weakLaw (d : SmoothPeriodicScalarInput) : ℝ → ProbabilityMeasure UnitAddCircle :=
  d.selectedSequence.torusFactorLaw d.auxiliaryProfile d.selectedLimit

/-- The occupation density is constructed by Fubini, not assumed to be smooth. -/
def weakDensity (d : SmoothPeriodicScalarInput) : ℝ × ℝ → ℝ :=
  lastCoordinateMarginal (volume.restrict (Icc (0:ℝ) 1)) d.selectedLimit.density

theorem weakLaw_continuous (d : SmoothPeriodicScalarInput) : Continuous d.weakLaw :=
  d.selectedSequence.torusFactorLaw_continuous d.auxiliaryProfile d.selectedLimit

theorem weakLaw_initial (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ)) :
    (∫ z, h z ∂(d.weakLaw 0 : Measure UnitAddCircle))=
      ∫ y in Icc 0 d.L, d.r y*h ((y/d.L : ℝ) : UnitAddCircle) := by
  rw [weakLaw,d.selectedSequence.torusFactorLaw_initial d.auxiliaryProfile d.selectedLimit]
  exact d.auxiliary_initial_factor_integral h

theorem weakDensity_integrable (d : SmoothPeriodicScalarInput) :
    Integrable d.weakDensity (volume.prod (volume.restrict (Icc 0 d.L))) :=
  lastCoordinateMarginal_integrable volume _ _ _ (L1.integrable_coeFn d.selectedLimit.density)

theorem weakDensity_nonnegative (d : SmoothPeriodicScalarInput) :
    ∀ᵐ ty ∂volume.prod (volume.restrict (Icc 0 d.L)), 0≤d.weakDensity ty :=
  lastCoordinateMarginal_nonnegative volume _ _ _ d.selectedLimit.nonnegative

theorem weakDensity_total_mass (d : SmoothPeriodicScalarInput) :
    (∫ ty, d.weakDensity ty ∂volume.prod (volume.restrict (Icc 0 d.L)))=d.T := by
  exact (lastCoordinateMarginal_integral volume _ _ _
    (L1.integrable_coeFn d.selectedLimit.density)).trans d.selectedLimit.mass

/-- No new subsequence is extracted to construct the scalar density. -/
theorem weakDensity_strong_limit (d : SmoothPeriodicScalarInput) :
    Tendsto (fun j => ∫ ty,
      |lastCoordinateMarginal (volume.restrict (Icc (0:ℝ) 1))
        (d.selectedSequence.density (d.selectedLimit.index j)) ty-d.weakDensity ty|
      ∂volume.prod (volume.restrict (Icc 0 d.L))) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _
    (d.selectedSequence.density_limit_L1_integral _ _ d.selectedLimit.strong)
  intro j
  exact lastCoordinateMarginal_L1_contraction volume _ _ _ _
    (d.selectedSequence.density_integrable _) (L1.integrable_coeFn d.selectedLimit.density)

/-- The occupation density belongs to the SAME continuous probability curve.
This equality is for each continuous spatial test; a measure identity is
proved separately when an arbitrary Borel test is needed. -/
theorem weakLaw_occupation_moments (d : SmoothPeriodicScalarInput)
    (h : C(UnitAddCircle,ℝ)) :
    (fun t => ∫ z, h z ∂(d.weakLaw t : Measure UnitAddCircle)) =ᵐ[compactTimeMeasure d.T]
      (fun t => ∫ y in Icc 0 d.L, d.weakDensity (t,y)*h ((y/d.L : ℝ) : UnitAddCircle)) := by
  let F : C(UnitAddTorus (Fin 2),ℝ) :=
    ⟨fun z => h (z 1),h.continuous.comp (continuous_apply 1)⟩
  have hp : Integrable d.selectedLimit.density d.selectedSequence.occupationBase :=
    (L1.integrable_coeFn d.selectedLimit.density).mono_measure d.selectedSequence.occupationBase_le
  have hi := hp.prod_right_ae
  have he := d.selectedSequence.torusLawReal_occupation_moments d.auxiliaryProfile d.selectedLimit F
  filter_upwards [hi,he] with t ht he
  rw [weakLaw,d.selectedSequence.torusFactorLaw_integral d.auxiliaryProfile d.selectedLimit t h h.continuous.measurable]
  change (∫ z, F z ∂(d.selectedSequence.torusLawReal d.auxiliaryProfile d.selectedLimit t :
    Measure (UnitAddTorus (Fin 2))))=_
  rw [he]
  let H : ℝ × ℝ → ℝ := fun z => h ((z.2/d.L : ℝ) : UnitAddCircle)
  have hH : Continuous H := h.continuous.comp
    (continuous_quotient_mk'.comp (continuous_snd.div_const d.L))
  have hb : ∀ᵐ z ∂rectangleMeasure 1 d.L, ‖H z‖≤‖h‖ :=
    ae_of_all _ (fun z => h.norm_coe_le_norm _)
  have hprod := ht.mul_bdd hH.aestronglyMeasurable hb
  change (∫ z, H z*d.selectedLimit.density (t,z) ∂rectangleMeasure 1 d.L)=_
  simp_rw [mul_comm (H _)]
  change Integrable (fun z => d.selectedLimit.density (t,z)*H z)
    ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc 0 d.L))) at hprod
  change (∫ z, d.selectedLimit.density (t,z)*H z
    ∂(volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc 0 d.L)))=_
  rw [integral_prod _ hprod,integral_integral_swap hprod]
  simp only [H,weakDensity,lastCoordinateMarginal,integral_mul_const]

theorem weakDensity_mass_one (d : SmoothPeriodicScalarInput) :
    ∀ᵐ t ∂compactTimeMeasure d.T, (∫ y in Icc 0 d.L, d.weakDensity (t,y))=1 := by
  have hh := d.weakLaw_occupation_moments (ContinuousMap.const _ (1:ℝ))
  filter_upwards [hh] with t ht
  simpa using ht.symm

end SmoothPeriodicScalarInput
end
end LSV
