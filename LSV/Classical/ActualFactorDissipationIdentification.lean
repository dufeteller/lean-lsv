import LSV.ActualFactorDissipationIdentification
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualFactorFisherCoefficients
import LSV.Classical.FiniteFactorDissipationDual

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def factorDissipationDual (n : ℕ) (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  -2*(∫ w, S.density n w*periodicTimeTestDerivative _ _ (0,1) φ w
    ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    (∫ w, S.factorInverseDensity n w*(φ w)^2 ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)

def limitFactorDissipationDual (L : S.StrongDensityLimit)
    (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  -2*(∫ w, L.density w*periodicTimeTestDerivative _ _ (0,1) φ w
    ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    (∫ w, S.limitFactorInverseDensity L w*(φ w)^2 ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)

theorem actual_factor_dissipation_dual_bound (hg : g.SmoothFactorTimeProfile) :
    ∃ B : ℝ, 0≤B ∧ ∀ n (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly),
      S.factorDissipationDual n φ≤B := by
  obtain ⟨B,hB,hBudget⟩ := S.actual_dissipation_sum_budget hg
  refine ⟨B,hB,?_⟩
  intro n φ
  let μz := rectangleMeasure g.initial.Lx g.initial.Ly
  let E := finiteCellStep (g.tau (n+1)) (fun j : Fin (n+1) => ((S.trajectory n).D j.succ).dissipation)
  have hi1 : Integrable (fun w => S.density n w*periodicTimeTestDerivative _ _ (0,1) φ w)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.density_active_rect_integrable n) _
      (periodicTimeTest_derivative_continuous φ (0,1))
  have hi2 : Integrable (fun w => S.factorInverseDensity n w*(φ w)^2)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.factorInverseDensity_integrable hg n)
      (fun w => (φ w)^2) (φ.property.1.continuous.pow 2)
  have hE : Integrable E volume := finiteCellStep_integrable _ _
  have hE0 : ∀ t, 0≤E t := finiteCellStep_nonnegative _ _ (fun j =>
    ((S.trajectory n).D j.succ).dissipation_nonnegative)
  have hb : ∀ᵐ t ∂activeTimeMeasure g.T,
      -2*(∫ z, S.density n (t,z)*periodicTimeTestDerivative _ _ (0,1) φ (t,z) ∂μz)-
        (∫ z, S.factorInverseDensity n (t,z)*(φ (t,z))^2 ∂μz)≤E t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htime : t ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
    obtain ⟨j,hj⟩ := gridTimeCell_cover _ _ htime
    let d := (S.trajectory n).D j.succ
    have hprof := (S.trajectory n).profile j.succ
    have hφ : PeriodicXY (fun z => φ (t,z)) d.Lx d.Ly := by
      rw [hprof.1,hprof.2.1]; exact φ.property.2 t
    have hh := d.factor_dissipation_dual_bound (fun z => φ (t,z))
      (periodicTimeTest_smooth_slice φ t) hφ
    have hp (z : ℝ × ℝ) : S.density n (t,z)=d.p z :=
      congrFun ((S.trajectory n).gridDensity_on_cell j t hj) z
    have hc (z : ℝ × ℝ) : S.factorInverseDensity n (t,z)=d.p z/(d.eta z.2)^2 :=
      finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ j t hj
    have hder (z : ℝ × ℝ) : periodicTimeTestDerivative _ _ (0,1) φ (t,z)=partialY (fun z => φ (t,z)) z :=
      spatialTimeDerivative_y_slice (φ : ℝ × (ℝ × ℝ) → ℝ) φ.property.1 t z
    simp_rw [hp,hc,hder]
    have hμ : μz=rectangleMeasure d.Lx d.Ly := by rw [hprof.1,hprof.2.1]; rfl
    rw [hμ]
    have he : E t=d.dissipation := finiteCellStep_on_cell (g.tau (n+1))
      (g.tau_positive _ (Nat.succ_pos n)) (fun k : Fin (n+1) => ((S.trajectory n).D k.succ).dissipation) j t hj
    exact hh.trans_eq he.symm
  have houter : S.factorDissipationDual n φ =
      ∫ t, -2*(∫ z, S.density n (t,z)*periodicTimeTestDerivative _ _ (0,1) φ (t,z) ∂μz)-
        (∫ z, S.factorInverseDensity n (t,z)*(φ (t,z))^2 ∂μz) ∂activeTimeMeasure g.T := by
    unfold factorDissipationDual activeRectMeasure
    dsimp only [μz]
    erw [integral_prod _ hi1,integral_prod _ hi2,
      integral_sub (hi1.integral_prod_left.const_mul (-2)) hi2.integral_prod_left,integral_const_mul]
  rw [houter]
  have hi := (hi1.integral_prod_left.const_mul (-2)).sub hi2.integral_prod_left
  refine (integral_mono_ae hi (hE.mono_measure Measure.restrict_le_self) hb).trans ?_
  refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hE0) hE).trans ?_
  rw [finiteCellStep_integral _ (g.tau_positive _ (Nat.succ_pos n)).le]
  exact hBudget n

theorem actual_factor_dissipation_dual_tendsto (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    Tendsto (fun j => S.factorDissipationDual (L.index j) φ)
      atTop (𝓝 (S.limitFactorDissipationDual L φ)) := by
  have hd := S.actual_density_active_rect_test_limit L _ (periodicTimeTest_derivative_continuous φ (0,1))
  have hc := S.actual_factor_inverse_density_L1 hg L
  obtain ⟨C,hC,hb⟩ := continuous_active_rect_bound g.T g.initial.Lx g.initial.Ly
    (fun w => (φ w)^2) (φ.property.1.continuous.pow 2)
  have ht := l1_test_integral_tendsto (fun j => S.factorInverseDensity (L.index j))
    (S.limitFactorInverseDensity L) (fun w => (φ w)^2) C
    (fun j => S.factorInverseDensity_integrable hg _) hc.1 (φ.property.1.continuous.pow 2).aestronglyMeasurable
    hC hb hc.2.2
  exact (hd.const_mul (-2)).sub ht

/-- The factor dissipation is the weighted square of an ACTUAL weak y
 derivative of this SAME limit p. All dual bounds and coefficient limits are
 discharged from the solved approximations; none is an extra premise. -/
theorem actual_factor_dissipation_identification (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (0,1) ∧
      Integrable (fun w => (g.timeEta (w.1,w.2.2))^2*(D w)^2/L.density w)
        (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∀ w, L.density w=0 → D w=0) ∧
      (∫ w, (g.timeEta (w.1,w.2.2))^2*(D w)^2/L.density w
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
          sSup (range (S.limitFactorDissipationDual L)) := by
  have hp := S.actual_density_active_rect_L1 L
  have hc := S.actual_factor_inverse_density_L1 hg L
  obtain ⟨B,_,hB⟩ := S.actual_factor_dissipation_dual_bound hg
  have hb : BddAbove (range (S.limitFactorDissipationDual L)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨φ,rfl⟩
    exact le_of_tendsto (S.actual_factor_dissipation_dual_tendsto hg L φ)
      (Eventually.of_forall (fun j => hB (L.index j) φ))
  obtain ⟨D,hw,hI,hzero,he⟩ := periodic_space_time_fisher_identification
    g.T g.initial.Lx g.initial.Ly L.density (S.limitFactorInverseDensity L) (0,1)
    hp.1 hc.1 hc.2.1 hb
  have hform : (fun w => (D w)^2/S.limitFactorInverseDensity L w)=
      (fun w => (g.timeEta (w.1,w.2.2))^2*(D w)^2/L.density w) := by
    funext w
    have hcw : S.limitFactorInverseDensity L w=L.density w/(g.timeEta (w.1,w.2.2))^2 := by
      dsimp [limitFactorInverseDensity,ClassicalPeriodicScalarCurve.timeFactorInverseWeight]
      rw [div_eq_mul_inv,mul_comm]
    rw [hcw,div_div_eq_mul_div,mul_comm]
  refine ⟨D,hw,hform ▸ hI,?_,?_⟩
  · intro w hw0
    exact hzero w (by simp [limitFactorInverseDensity,hw0])
  · rw [← hform]
    exact he
end ClassicalSelectedFiniteDensitySequence
end
end LSV
