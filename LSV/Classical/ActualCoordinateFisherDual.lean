import LSV.ActualCoordinateFisherDual
import LSV.Classical.OriginalPeriodicExistence
import LSV.FiniteCoordinateFisherDual

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def densityCoordinateDual (n : ℕ) (i : Fin 2)
    (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  -2*(∫ w, S.density n w*periodicTimeTestDerivative _ _ (coordinateVector i) φ w
    ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    (∫ w, S.density n w*(φ w)^2 ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)

theorem density_active_rect_integrable (n : ℕ) :
    Integrable (S.density n) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
  (S.density_integrable n).mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))

theorem densityCoordinateDual_bound (n : ℕ) (i : Fin 2)
    (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : S.densityCoordinateDual n i φ≤S.B := by
  let μz := rectangleMeasure g.initial.Lx g.initial.Ly
  let E := finiteCellStep (g.tau (n+1)) (fun j : Fin (n+1) =>
    ((S.trajectory n).D j.succ).priceFisher+((S.trajectory n).D j.succ).factorFisher)
  have hi1 := periodicTimeTest_product_integrable _ _ _ _ (S.density_active_rect_integrable n) _
    (periodicTimeTest_derivative_continuous φ (coordinateVector i))
  have hi2 : Integrable (fun w => S.density n w*(φ w)^2)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.density_active_rect_integrable n) (fun w => (φ w)^2)
    (φ.property.1.continuous.pow 2)
  have hE : Integrable E volume := finiteCellStep_integrable _ _
  have hE0 : ∀ t, 0≤E t := finiteCellStep_nonnegative _ _ (fun j => by
    have hx := ((S.trajectory n).D j.succ).coordinateFisher_nonnegative 0
    have hy := ((S.trajectory n).D j.succ).coordinateFisher_nonnegative 1
    simp only [TorusLSVData.coordinateFisher,ite_true,Fin.zero_eta] at hx
    norm_num [TorusLSVData.coordinateFisher] at hy
    exact add_nonneg hx hy)
  have hb : ∀ᵐ t ∂activeTimeMeasure g.T,
      -2*(∫ z, S.density n (t,z)*periodicTimeTestDerivative _ _ (coordinateVector i) φ (t,z) ∂μz)-
        (∫ z, S.density n (t,z)*(φ (t,z))^2 ∂μz) ≤ E t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htime : t ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
    obtain ⟨j,hj⟩ := gridTimeCell_cover _ _ htime
    let d := (S.trajectory n).D j.succ
    have hprof := (S.trajectory n).profile j.succ
    have hφ : PeriodicXY (fun z => φ (t,z)) d.Lx d.Ly := by
      rw [hprof.1,hprof.2.1]; exact φ.property.2 t
    have hh := d.coordinateFisher_dual_bound i (fun z => φ (t,z))
      (periodicTimeTest_smooth_slice φ t) hφ
    have hdens : (fun z => S.density n (t,z))=d.p := (S.trajectory n).gridDensity_on_cell j t hj
    simp_rw [periodicTimeTest_coordinate_slice] 
    change -2*(∫ z, S.density n (t,z)*coordinateDerivative i (fun z => φ (t,z)) z ∂μz)-
      (∫ z, S.density n (t,z)*(φ (t,z))^2 ∂μz)≤E t
    simp_rw [show ∀ z, S.density n (t,z)=d.p z from fun z => congrFun hdens z]
    have hμ : μz=rectangleMeasure d.Lx d.Ly := by rw [hprof.1,hprof.2.1]; rfl
    rw [hμ]
    have hsum : d.coordinateFisher i≤d.priceFisher+d.factorFisher := by
      have hx := d.coordinateFisher_nonnegative 0
      have hy := d.coordinateFisher_nonnegative 1
      norm_num [TorusLSVData.coordinateFisher] at hx hy
      by_cases hii : i=0 <;> simp only [TorusLSVData.coordinateFisher,hii,ite_true,ite_false] <;> linarith
    have he : E t=d.priceFisher+d.factorFisher := finiteCellStep_on_cell
      (g.tau (n+1)) (g.tau_positive _ (Nat.succ_pos n))
      (fun k : Fin (n+1) => ((S.trajectory n).D k.succ).priceFisher+((S.trajectory n).D k.succ).factorFisher) j t hj
    exact (hh.trans hsum).trans_eq he.symm
  have houter : S.densityCoordinateDual n i φ =
      ∫ t, -2*(∫ z, S.density n (t,z)*periodicTimeTestDerivative _ _ (coordinateVector i) φ (t,z) ∂μz)-
        (∫ z, S.density n (t,z)*(φ (t,z))^2 ∂μz) ∂activeTimeMeasure g.T := by
    unfold densityCoordinateDual activeRectMeasure
    dsimp only [μz]
    erw [integral_prod _ hi1,integral_prod _ hi2,
      integral_sub (hi1.integral_prod_left.const_mul (-2)) hi2.integral_prod_left,integral_const_mul]
  rw [houter]
  have houteri := (hi1.integral_prod_left.const_mul (-2)).sub hi2.integral_prod_left
  refine (integral_mono_ae houteri (hE.mono_measure Measure.restrict_le_self) hb).trans ?_
  have hfull : (∫ t, E t ∂activeTimeMeasure g.T)≤∫ t, E t :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ hE0) hE
  refine hfull.trans ?_
  rw [finiteCellStep_integral _ (g.tau_positive _ (Nat.succ_pos n)).le]
  exact S.fisher_budget n
end ClassicalSelectedFiniteDensitySequence
end
end LSV
