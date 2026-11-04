import LSV.Classical.SelectedEntropyDistribution
import LSV.ActualTotalDissipationDual
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualCenteredPriceFields

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def centeredPriceDual (n : ℕ) (ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  -2*(∫ w, S.centeredPriceDensity n w*periodicTimeTestDerivative _ _ (1,0) ψ w
      ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    2*(∫ w, (S.centeredPriceShift n w*S.centeredPriceDensity n w)*ψ w
      ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    (∫ w, S.centeredPriceInverseDensity n w*(ψ w)^2 ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)

def limitCenteredPriceDual (L : S.StrongDensityLimit)
    (ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  -2*(∫ w, S.limitCenteredPriceDensity L w*periodicTimeTestDerivative _ _ (1,0) ψ w
      ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    2*(∫ w, (S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)*ψ w
      ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
    (∫ w, S.limitCenteredPriceInverseDensity L w*(ψ w)^2 ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)

def totalDissipationDual (n : ℕ)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  S.centeredPriceDual n Ψ.1+S.factorDissipationDual n Ψ.2

def limitTotalDissipationDual (L : S.StrongDensityLimit)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) : ℝ :=
  S.limitCenteredPriceDual L Ψ.1+S.limitFactorDissipationDual L Ψ.2

theorem actual_centered_price_dual_tendsto (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    Tendsto (fun j => S.centeredPriceDual (L.index j) ψ) atTop (𝓝 (S.limitCenteredPriceDual L ψ)) := by
  have hh := S.actual_centered_price_fields_L1 hg L
  have htest {fn : ℕ → ℝ × (ℝ × ℝ) → ℝ} {f : ℝ × (ℝ × ℝ) → ℝ}
      (hfn : ∀ j, Integrable (fn j) (activeRectMeasure g.T g.initial.Lx g.initial.Ly))
      (hf : Integrable f (activeRectMeasure g.T g.initial.Lx g.initial.Ly))
      (ht : Tendsto (fun j => ∫ w, |fn j w-f w| ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0))
      (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
      Tendsto (fun j => ∫ w, fn j w*F w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)
        atTop (𝓝 (∫ w, f w*F w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)) := by
    obtain ⟨C,hC,hb⟩ := continuous_active_rect_bound g.T g.initial.Lx g.initial.Ly F hF
    exact l1_test_integral_tendsto fn f F C hfn hf hF.aestronglyMeasurable hC hb ht
  have ht1 := htest (fun j => S.centeredPriceDensity_integrable hg _) hh.1.1 hh.1.2
    _ (periodicTimeTest_derivative_continuous ψ (1,0))
  have ht2 := htest (fun j => S.centeredPriceShiftFlux_integrable hg _) hh.2.2.1 hh.2.2.2
    _ ψ.property.1.continuous
  have ht3 := htest (fun j => S.centeredPriceInverseDensity_integrable hg _) hh.2.1.1 hh.2.1.2
    (fun w => (ψ w)^2) (ψ.property.1.continuous.pow 2)
  exact ((ht1.const_mul (-2)).sub (ht2.const_mul 2)).sub ht3

theorem actual_total_dissipation_dual_tendsto (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    Tendsto (fun j => S.totalDissipationDual (L.index j) Ψ) atTop (𝓝 (S.limitTotalDissipationDual L Ψ)) :=
  (S.actual_centered_price_dual_tendsto hg L Ψ.1).add (S.actual_factor_dissipation_dual_tendsto hg L Ψ.2)

def totalDissipationTimeDual (n : ℕ)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) (t : ℝ) : ℝ :=
  (-2*(∫ z, S.centeredPriceDensity n (t,z)*periodicTimeTestDerivative _ _ (1,0) Ψ.1 (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)-
    2*(∫ z, (S.centeredPriceShift n (t,z)*S.centeredPriceDensity n (t,z))*Ψ.1 (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)-
    (∫ z, S.centeredPriceInverseDensity n (t,z)*(Ψ.1 (t,z))^2 ∂rectangleMeasure g.initial.Lx g.initial.Ly))+
  (-2*(∫ z, S.density n (t,z)*periodicTimeTestDerivative _ _ (0,1) Ψ.2 (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)-
    (∫ z, S.factorInverseDensity n (t,z)*(Ψ.2 (t,z))^2 ∂rectangleMeasure g.initial.Lx g.initial.Ly))

/-- The actual finite IBP inequality holds a.e. in time, BEFORE any choice
of a nonnegative time multiplier. -/
theorem actual_total_dissipation_time_dual (hg : g.SmoothFactorTimeProfile) (n : ℕ)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    Integrable (S.totalDissipationTimeDual n Ψ) (activeTimeMeasure g.T) ∧
      (∀ᵐ t ∂activeTimeMeasure g.T, S.totalDissipationTimeDual n Ψ t≤S.entropyDissipation n t) ∧
      S.totalDissipationDual n Ψ=∫ t, S.totalDissipationTimeDual n Ψ t ∂activeTimeMeasure g.T := by
  let ψ := Ψ.1
  let χ := Ψ.2
  let μz := rectangleMeasure g.initial.Lx g.initial.Ly
  let E := finiteCellStep (g.tau (n+1)) (fun j : Fin (n+1) => ((S.trajectory n).D j.succ).dissipation)
  let A := fun w => S.centeredPriceDensity n w*periodicTimeTestDerivative _ _ (1,0) ψ w
  let B := fun w => (S.centeredPriceShift n w*S.centeredPriceDensity n w)*ψ w
  let C := fun w => S.centeredPriceInverseDensity n w*(ψ w)^2
  let D := fun w => S.density n w*periodicTimeTestDerivative _ _ (0,1) χ w
  let H := fun w => S.factorInverseDensity n w*(χ w)^2
  have hiA : Integrable A (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.centeredPriceDensity_integrable hg n) _
      (periodicTimeTest_derivative_continuous ψ (1,0))
  have hiB : Integrable B (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.centeredPriceShiftFlux_integrable hg n) _ ψ.property.1.continuous
  have hiC : Integrable C (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.centeredPriceInverseDensity_integrable hg n) _ (ψ.property.1.continuous.pow 2)
  have hiD : Integrable D (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.density_active_rect_integrable n) _
      (periodicTimeTest_derivative_continuous χ (0,1))
  have hiH : Integrable H (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    periodicTimeTest_product_integrable _ _ _ _ (S.factorInverseDensity_integrable hg n) _ (χ.property.1.continuous.pow 2)
  have hE : Integrable E volume := finiteCellStep_integrable _ _
  have hE0 : ∀ t, 0≤E t := finiteCellStep_nonnegative _ _ (fun j =>
    ((S.trajectory n).D j.succ).dissipation_nonnegative)
  let Q := fun t => (-2*(∫ z, A (t,z) ∂μz)-2*(∫ z, B (t,z) ∂μz)-
      (∫ z, C (t,z) ∂μz))+(-2*(∫ z, D (t,z) ∂μz)-(∫ z, H (t,z) ∂μz))
  have hiQ : Integrable Q (activeTimeMeasure g.T) :=
    (((hiA.integral_prod_left.const_mul (-2)).sub (hiB.integral_prod_left.const_mul 2)).sub hiC.integral_prod_left).add
      ((hiD.integral_prod_left.const_mul (-2)).sub hiH.integral_prod_left)
  have hb : ∀ᵐ t ∂activeTimeMeasure g.T, Q t≤E t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htt
    have htime : t∈Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
    obtain ⟨j,hj⟩ := gridTimeCell_cover _ _ htime
    let d := (S.trajectory n).D j.succ
    have hprof := (S.trajectory n).profile j.succ
    have hψ : PeriodicXY (fun z => ψ (t,z)) d.Lx d.Ly := by
      rw [hprof.1,hprof.2.1]; exact ψ.property.2 t
    have hχ : PeriodicXY (fun z => χ (t,z)) d.Lx d.Ly := by
      rw [hprof.1,hprof.2.1]; exact χ.property.2 t
    have hh := d.total_dissipation_dual_split_bound (fun z => ψ (t,z)) (fun z => χ (t,z))
      (periodicTimeTest_smooth_slice ψ t) (periodicTimeTest_smooth_slice χ t) hψ hχ
    have hx (z : ℝ × ℝ) := S.centeredPrice_fields_on_cell hg n j t hj z
    have hp (z : ℝ × ℝ) : S.density n (t,z)=d.p z :=
      congrFun ((S.trajectory n).gridDensity_on_cell j t hj) z
    have hc (z : ℝ × ℝ) : S.factorInverseDensity n (t,z)=d.p z/(d.eta z.2)^2 :=
      finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ j t hj
    have hdx (z : ℝ × ℝ) : periodicTimeTestDerivative _ _ (1,0) ψ (t,z)=partialX (fun z => ψ (t,z)) z :=
      spatialTimeDerivative_x_slice _ ψ.property.1 t z
    have hdy (z : ℝ × ℝ) : periodicTimeTestDerivative _ _ (0,1) χ (t,z)=partialY (fun z => χ (t,z)) z :=
      spatialTimeDerivative_y_slice _ χ.property.1 t z
    change (-2*(∫ z, A (t,z) ∂μz)-2*(∫ z, B (t,z) ∂μz)-(∫ z, C (t,z) ∂μz))+
      (-2*(∫ z, D (t,z) ∂μz)-(∫ z, H (t,z) ∂μz))≤_
    dsimp only [A,B,C,D,H]
    simp_rw [(fun z => (hx z).1),(fun z => (hx z).2.1),(fun z => (hx z).2.2),hp,hc,hdx,hdy]
    have hμ : μz=rectangleMeasure d.Lx d.Ly := by rw [hprof.1,hprof.2.1]; rfl
    rw [hμ]
    have he : E t=d.dissipation := finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ j t hj
    exact hh.trans_eq he.symm
  have houter : S.totalDissipationDual n Ψ=∫ t, Q t ∂activeTimeMeasure g.T := by
    unfold totalDissipationDual centeredPriceDual factorDissipationDual
    change (-2*(∫ w, A w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-
      2*(∫ w, B w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-(∫ w, C w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly))+
      (-2*(∫ w, D w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)-(∫ w, H w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly))=_
    unfold activeRectMeasure
    erw [integral_prod _ hiA,integral_prod _ hiB,integral_prod _ hiC,integral_prod _ hiD,integral_prod _ hiH]
    dsimp only [Q,μz]
    erw [integral_add
      (((hiA.integral_prod_left.const_mul (-2)).sub (hiB.integral_prod_left.const_mul 2)).sub hiC.integral_prod_left)
      ((hiD.integral_prod_left.const_mul (-2)).sub hiH.integral_prod_left)]
    erw [integral_sub ((hiA.integral_prod_left.const_mul (-2)).sub (hiB.integral_prod_left.const_mul 2)) hiC.integral_prod_left,
      integral_sub (hiA.integral_prod_left.const_mul (-2)) (hiB.integral_prod_left.const_mul 2),
      integral_sub (hiD.integral_prod_left.const_mul (-2)) hiH.integral_prod_left]
    simp only [integral_const_mul]
  exact ⟨hiQ,hb,houter⟩

/-- Actual joint dual inequality on each grid, with ONE common budget. -/
theorem actual_total_dissipation_dual_integral_bound (hg : g.SmoothFactorTimeProfile) (n : ℕ)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    S.totalDissipationDual n Ψ≤
      ∑ j : Fin (n+1), g.tau (n+1)*((S.trajectory n).D j.succ).dissipation := by
  obtain ⟨hi,hb,he⟩ := S.actual_total_dissipation_time_dual hg n Ψ
  rw [he]
  have hiE : Integrable (S.entropyDissipation n) volume := finiteCellStep_integrable _ _
  have hE0 : ∀ t, 0≤S.entropyDissipation n t := finiteCellStep_nonnegative _ _
    (fun j => ((S.trajectory n).D j.succ).dissipation_nonnegative)
  refine (integral_mono_ae hi (hiE.mono_measure Measure.restrict_le_self) hb).trans ?_
  refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hE0) hiE).trans_eq ?_
  exact finiteCellStep_integral _ (g.tau_positive _ (Nat.succ_pos n)).le _

theorem actual_total_dissipation_dual_uniform_bound (hg : g.SmoothFactorTimeProfile) :
    ∃ B : ℝ, 0≤B ∧ ∀ n Ψ, S.totalDissipationDual n Ψ≤B := by
  obtain ⟨B,hB,hbudget⟩ := S.actual_dissipation_sum_budget hg
  exact ⟨B,hB,fun n Ψ => (S.actual_total_dissipation_dual_integral_bound hg n Ψ).trans (hbudget n)⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
