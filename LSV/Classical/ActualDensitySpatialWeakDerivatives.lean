import LSV.ActualDensitySpatialWeakDerivatives
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualCoordinateFisherDual

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem actual_density_active_rect_L1 (L : S.StrongDensityLimit) :
    Integrable L.density (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly, 0≤L.density w) ∧
      Tendsto (fun j => ∫ w, |S.density (L.index j) w-L.density w|
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  have hle : activeRectMeasure g.T g.initial.Lx g.initial.Ly≤
      volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    Measure.prod_mono Measure.restrict_le_self (le_refl _)
  refine ⟨(L1.integrable_coeFn L.density).mono_measure hle,
    L.nonnegative.filter_mono (ae_mono hle),?_⟩
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _
    (S.density_limit_L1_integral _ _ L.strong)
  intro j
  exact integral_mono_measure hle (ae_of_all _ (fun _ => abs_nonneg _))
    (((S.density_integrable _).sub (L1.integrable_coeFn L.density)).abs)

theorem actual_density_active_rect_test_limit (L : S.StrongDensityLimit)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Tendsto (fun j => ∫ w, S.density (L.index j) w*F w
      ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)
      atTop (𝓝 (∫ w, L.density w*F w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)) := by
  have hh := S.actual_density_active_rect_L1 L
  obtain ⟨C,hC,hb⟩ := continuous_active_rect_bound g.T g.initial.Lx g.initial.Ly F hF
  exact l1_test_integral_tendsto (fun j => S.density (L.index j)) L.density F C
    (fun j => S.density_active_rect_integrable _) hh.1 hF.aestronglyMeasurable hC hb hh.2.2

def limitDensityCoordinateDual (L : S.StrongDensityLimit) (i : Fin 2)
    (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  -2*(∫ w, L.density w*periodicTimeTestDerivative _ _ (coordinateVector i) φ w
    ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    (∫ w, L.density w*(φ w)^2 ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)

theorem actual_density_coordinate_dual_tendsto (L : S.StrongDensityLimit) (i : Fin 2)
    (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    Tendsto (fun j => S.densityCoordinateDual (L.index j) i φ)
      atTop (𝓝 (S.limitDensityCoordinateDual L i φ)) := by
  have hd := S.actual_density_active_rect_test_limit L _
    (periodicTimeTest_derivative_continuous φ (coordinateVector i))
  have hv := S.actual_density_active_rect_test_limit L _ (φ.property.1.continuous.pow 2)
  exact (hd.const_mul (-2)).sub hv

/-- Weak spatial derivatives of the SAME actual density are constructed.
The dual bound is discharged from the solved finite Fisher estimates, rather
than imposed on the limit. All smooth space-time periodic tests are included. -/
theorem actual_density_spatial_weak_derivative (L : S.StrongDensityLimit) (i : Fin 2) :
    ∃ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        L.density D (coordinateVector i) ∧
      Integrable (fun w => (D w)^2/L.density w)
        (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∀ w, L.density w=0 → D w=0) ∧
      (∫ w, (D w)^2/L.density w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
        sSup (range (S.limitDensityCoordinateDual L i)) ∧
      (∫ w, (D w)^2/L.density w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)≤S.B := by
  have hh := S.actual_density_active_rect_L1 L
  have hb (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
      S.limitDensityCoordinateDual L i φ≤S.B :=
    le_of_tendsto (S.actual_density_coordinate_dual_tendsto L i φ)
      (Eventually.of_forall (fun j => S.densityCoordinateDual_bound _ i φ))
  have hbounded : BddAbove (range (S.limitDensityCoordinateDual L i)) :=
    ⟨S.B,by rintro _ ⟨φ,rfl⟩; exact hb φ⟩
  obtain ⟨D,hw,hI,hzero,he⟩ := periodic_space_time_fisher_identification g.T g.initial.Lx g.initial.Ly
    L.density L.density (coordinateVector i) hh.1 hh.1 hh.2.1 hbounded
  refine ⟨D,hw,hI,hzero,he,?_⟩
  rw [he]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨φ,rfl⟩
  exact hb φ
end ClassicalSelectedFiniteDensitySequence
end
end LSV
