import LSV.ScalarConstructedOccupation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- All smooth time-space tests periodic in the scalar spatial coordinate. -/
def scalarPeriodicTests (L : ℝ) : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ ∀ t, Function.Periodic (fun y => φ (t,y)) L}
  zero_mem' := ⟨contDiff_const,fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,fun t => (hf.2 t).add (hg.2 t)⟩
  smul_mem' c _φ hφ := ⟨contDiff_const.smul hφ.1,fun t => (hφ.2 t).smul c⟩

instance (L : ℝ) : CoeFun (scalarPeriodicTests L) (fun _ => ℝ × ℝ → ℝ) := ⟨fun φ => φ.val⟩

def scalarPeriodicValue (L : ℝ) : scalarPeriodicTests L →ₗ[ℝ] ((ℝ × ℝ) → ℝ) :=
  (scalarPeriodicTests L).subtype

def scalarPeriodicDerivative (L : ℝ) : scalarPeriodicTests L →ₗ[ℝ] ((ℝ × ℝ) → ℝ) where
  toFun φ z := fderiv ℝ (φ : ℝ × ℝ → ℝ) z (0,1)
  map_add' φ ψ := by
    funext z
    exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (0,1))
      (fderiv_add (φ.property.1.differentiable (by simp) z) (ψ.property.1.differentiable (by simp) z))
  map_smul' c φ := by
    funext z
    simp only [RingHom.id_apply]
    exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (0,1))
      (fderiv_const_smul (φ.property.1.differentiable (by simp) z) c)

def scalarPeriodicLift (Lx L : ℝ) (φ : scalarPeriodicTests L) : periodicSpaceTimeTests Lx L :=
  ⟨fun w => φ (w.1,w.2.2),
    φ.property.1.comp (contDiff_fst.prodMk contDiff_snd.snd),
    fun t => ⟨fun _ _ => rfl,fun _ y => φ.property.2 t y⟩⟩

theorem scalarPeriodicLift_derivative (Lx L : ℝ) (φ : scalarPeriodicTests L)
    (w : ℝ × (ℝ × ℝ)) :
    periodicTimeTestDerivative Lx L (0,1) (scalarPeriodicLift Lx L φ) w=
      scalarPeriodicDerivative L φ (w.1,w.2.2) := by
  let A : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hA : HasFDerivAt (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2)) A w := A.hasFDerivAt
  have hc := (φ.property.1.differentiable (by simp) (w.1,w.2.2)).hasFDerivAt.comp w hA
  have he := congrArg (fun A : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ => A (0,(0,1))) hc.fderiv
  exact he

theorem scalarPeriodicDerivative_continuous (L : ℝ) (φ : scalarPeriodicTests L) :
    Continuous (scalarPeriodicDerivative L φ) :=
  (smooth_partialY (φ : ℝ × ℝ → ℝ) φ.property.1).continuous

def HasScalarPeriodicWeakDerivative (T L : ℝ) (q Q : ℝ × ℝ → ℝ) : Prop :=
  Integrable q (activePriceMeasure T L) ∧ Integrable Q (activePriceMeasure T L) ∧
    ∀ φ : scalarPeriodicTests L,
      (∫ ty, Q ty*φ ty ∂activePriceMeasure T L)=
        -(∫ ty, q ty*scalarPeriodicDerivative L φ ty ∂activePriceMeasure T L)

theorem scalar_periodic_product_integrable (T L : ℝ) (q F : ℝ × ℝ → ℝ)
    (hq : Integrable q (activePriceMeasure T L)) (hF : Continuous F) :
    Integrable (fun ty => q ty*F ty) (activePriceMeasure T L) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  have ht : ∀ᵐ ty ∂activePriceMeasure T L, ty.1∈Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hy : ∀ᵐ ty ∂activePriceMeasure T L, ty.2∈Icc 0 L :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  exact hq.mul_bdd hF.aestronglyMeasurable ((ht.and hy).mono
    (fun ty hty => hC ty ⟨⟨hty.1.1.le,hty.1.2⟩,hty.2⟩))

namespace SmoothPeriodicScalarInput

theorem weakDensity_active_integrable (d : SmoothPeriodicScalarInput) :
    Integrable d.weakDensity (activePriceMeasure d.T d.L) :=
  d.weakDensity_integrable.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

theorem weakDensity_active_nonnegative (d : SmoothPeriodicScalarInput) :
    ∀ᵐ ty ∂activePriceMeasure d.T d.L, 0≤d.weakDensity ty :=
  d.weakDensity_nonnegative.filter_mono
    (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))

theorem weakDensity_test_integral (d : SmoothPeriodicScalarInput)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ ty, d.weakDensity ty*F ty ∂activePriceMeasure d.T d.L)=
      ∫ w, d.selectedLimit.density w*F (w.1,w.2.2) ∂activeRectMeasure d.T 1 d.L := by
  exact lastCoordinateMarginal_test_integral _ _ _ _ F
    (periodicTimeTest_product_integrable d.T 1 d.L _
      (d.selectedSequence.actual_density_active_rect_L1 d.selectedLimit).1 _
      (hF.comp (continuous_fst.prodMk continuous_snd.snd)))

/-- The scalar Fisher dual is bounded by the finite construction's budget.
This is derived for the actual marginal; it is not an extra regularity premise. -/
theorem weakDensity_fisher_dual_bound (d : SmoothPeriodicScalarInput)
    (φ : scalarPeriodicTests d.L) :
    -2*(∫ ty, d.weakDensity ty*scalarPeriodicDerivative d.L φ ty ∂activePriceMeasure d.T d.L)-
      (∫ ty, d.weakDensity ty*(φ ty)^2 ∂activePriceMeasure d.T d.L)≤d.selectedSequence.B := by
  rw [d.weakDensity_test_integral _ (scalarPeriodicDerivative_continuous d.L φ),
    d.weakDensity_test_integral (fun ty => (φ ty)^2) (φ.property.1.continuous.pow 2)]
  have he := d.selectedSequence.actual_density_coordinate_dual_tendsto d.selectedLimit 1
    (scalarPeriodicLift 1 d.L φ)
  have hb := le_of_tendsto he (Eventually.of_forall (fun j =>
    d.selectedSequence.densityCoordinateDual_bound (d.selectedLimit.index j) 1 (scalarPeriodicLift 1 d.L φ)))
  change -2*(∫ w, d.selectedLimit.density w*
    periodicTimeTestDerivative 1 d.L (0,1) (scalarPeriodicLift 1 d.L φ) w
    ∂activeRectMeasure d.T 1 d.L)-
      (∫ w, d.selectedLimit.density w*(φ (w.1,w.2.2))^2 ∂activeRectMeasure d.T 1 d.L)≤_ at hb
  simpa only [scalarPeriodicLift_derivative] using hb

/-- The SAME constructed scalar density has a genuine weak derivative and
finite Fisher integral. The bound may depend on this fixed torus and its
smooth initial density; it is not the uniform positive-time score estimate. -/
theorem weakDensity_fisher_regular (d : SmoothPeriodicScalarInput) :
    ∃ Q : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q ∧
      Integrable (fun ty => (Q ty)^2/d.weakDensity ty) (activePriceMeasure d.T d.L) ∧
      (∀ ty, d.weakDensity ty=0 → Q ty=0) ∧
      (∫ ty, (Q ty)^2/d.weakDensity ty ∂activePriceMeasure d.T d.L)≤d.selectedSequence.B := by
  have hi := d.weakDensity_active_integrable
  have hn := d.weakDensity_active_nonnegative
  have hb : BddAbove (range (fun φ : scalarPeriodicTests d.L =>
      -2*(∫ ty, d.weakDensity ty*scalarPeriodicDerivative d.L φ ty ∂activePriceMeasure d.T d.L)-
        (∫ ty, d.weakDensity ty*(φ ty)^2 ∂activePriceMeasure d.T d.L))) :=
    ⟨d.selectedSequence.B,by rintro _ ⟨φ,rfl⟩; exact d.weakDensity_fisher_dual_bound φ⟩
  obtain ⟨Q,hQ,hI,hw,hz,hE⟩ := distributional_fisher_identification d.weakDensity d.weakDensity
    (scalarPeriodicValue d.L) (scalarPeriodicDerivative d.L) hi.aemeasurable hn hi
    (fun φ => (memLp_two_iff_integrable_sq φ.property.1.continuous.aestronglyMeasurable).mpr
      ((integrable_weighted_measure _ _ hi.aemeasurable hn).mpr
        (scalar_periodic_product_integrable _ _ _ _ hi (φ.property.1.continuous.pow 2))))
    (fun φ => scalar_periodic_product_integrable _ _ _ _ hi (scalarPeriodicDerivative_continuous _ φ)) hb
  refine ⟨Q,⟨hi,hQ,hw⟩,hI,hz,?_⟩
  rw [hE]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨φ,rfl⟩
  exact d.weakDensity_fisher_dual_bound φ

end SmoothPeriodicScalarInput
end
end LSV
