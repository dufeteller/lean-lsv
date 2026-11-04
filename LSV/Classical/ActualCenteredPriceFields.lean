import LSV.ActualCenteredPriceFields
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualCenteredPriceCoefficients
import LSV.FiniteTotalDissipationDual
import LSV.PeriodicCenteredWeakDerivative

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def centeredPriceDensity (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  S.associatedCalibratedFlux n ((w.1,w.2.1),w.2.2)
def centeredPriceShift (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  S.associatedCenteredPriceShift n ((w.1,w.2.1),w.2.2)
def centeredPriceInverseDensity (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  S.centeredPriceDensity n w/g.associatedAveragedPrice n ((w.1,w.2.1),w.2.2)
def limitCenteredPriceDensity (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.limitCalibratedFlux L.density ((w.1,w.2.1),w.2.2)
def limitCenteredPriceShift (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  S.limitAssociatedCenteredPriceShift L ((w.1,w.2.1),w.2.2)
def limitCenteredPriceInverseDensity (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  S.limitCenteredPriceDensity L w/g.a (w.1,w.2.1)

theorem centeredPrice_fields_on_cell (hg : g.SmoothFactorTimeProfile) (n : ℕ)
    (i : Fin (n+1)) (t : ℝ) (ht : t∈gridTimeCell (g.tau (n+1)) i) (z : ℝ × ℝ) :
    S.centeredPriceDensity n (t,z)=((S.trajectory n).D i.succ).calibratedDensity z ∧
    S.centeredPriceShift n (t,z)=((S.trajectory n).D i.succ).centeredPriceShift z ∧
    S.centeredPriceInverseDensity n (t,z)=((S.trajectory n).D i.succ).calibratedDensity z/
      ((S.trajectory n).D i.succ).a z.1 := by
  let d := (S.trajectory n).D i.succ
  have hc := gridTimeCell_subset (g.tau (n+1)) (g.tau_positive (n+1) (Nat.succ_pos n)).le i ht
  have htT : t∈Ioc 0 g.T := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)] at hc
  have hF : S.centeredPriceDensity n (t,z)=d.calibratedDensity z := by
    rw [centeredPriceDensity,S.associated_flux_equals_finite_flux n ((t,z.1),z.2) htT]
    exact finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t ht
  have hq := (S.trajectory n).profile i.succ |>.2.2
  have hs : g.sampledPriceScore n (t,z.1)=d.S z.1 := by
    unfold ClassicalPeriodicScalarCurve.sampledPriceScore ClassicalPeriodicScalarCurve.sampledScalarField
      ClassicalPeriodicScalarCurve.sampledMarginal
    simp_rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t ht]
    have hd : deriv d.q z.1=g.qx (g.time (n+1) i.succ,z.1) := by
      rw [hq]; exact (g.q_slice_derivative _ _).deriv
    dsimp [TorusLSVData.S]; rw [hd,hq]; rfl
  have hv : g.associatedSampledField n g.timeLogX ((t,z.1),z.2)=d.ellX z := by
    unfold ClassicalPeriodicScalarCurve.associatedSampledField ClassicalPeriodicScalarCurve.sampledField
    rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t ht]
    dsimp only [d]
    rw [(S.trajectory n).candidate_eq i]
    rfl
  have hn : S.covarianceMeanField n (t,z.1)=d.n z.1 :=
    finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t ht
  have ha : g.associatedAveragedPrice n ((t,z.1),z.2)=d.a z.1 := by
    unfold ClassicalPeriodicScalarCurve.associatedAveragedPrice
    rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t ht]
    dsimp only [d]
    rw [(S.trajectory n).candidate_eq i]
    rfl
  exact ⟨hF,by dsimp [centeredPriceShift,associatedCenteredPriceShift,TorusLSVData.centeredPriceShift]; rw [hs,hv,hn],
    by dsimp [centeredPriceInverseDensity]; rw [hF,ha]⟩

theorem centeredPriceDensity_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.centeredPriceDensity n) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
  associated_to_rect_integrable _ _ _ _ (S.associated_flux_integrable_nonnegative hg n).1

theorem centeredPriceInverseDensity_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.centeredPriceInverseDensity n) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
  obtain ⟨C,_,hb,_⟩ := g.associatedInversePrice_bounds_tendsto
  have hi : Integrable (fun w => (g.associatedAveragedPrice n w)⁻¹*S.associatedCalibratedFlux n w)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) :=
    (S.associated_flux_integrable_nonnegative hg n).1.bdd_mul
      ((g.associatedAveragedPrice_measurable n).inv).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb n)
  have hi' : Integrable (fun w => S.associatedCalibratedFlux n w/g.associatedAveragedPrice n w)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    simpa only [div_eq_mul_inv,mul_comm] using hi
  exact associated_to_rect_integrable _ _ _ _ hi'

theorem centeredPriceShiftFlux_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (fun w => S.centeredPriceShift n w*S.centeredPriceDensity n w)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
  obtain ⟨C,_,hb⟩ := S.associatedCenteredPriceShift_uniform_bound hg
  have hi := (S.associated_flux_integrable_nonnegative hg n).1.bdd_mul
    (S.associatedCenteredPriceShift_measurable hg n).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb n)
  exact associated_to_rect_integrable _ _ _ _ hi

/-- All three actual coefficients needed by the centered dual converge for
this SAME density limit, without assuming any derivative convergence. -/
theorem actual_centered_price_fields_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    (Integrable (S.limitCenteredPriceDensity L) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun j => ∫ w, |S.centeredPriceDensity (L.index j) w-S.limitCenteredPriceDensity L w|
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) ∧
    (Integrable (S.limitCenteredPriceInverseDensity L) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun j => ∫ w, |S.centeredPriceInverseDensity (L.index j) w-S.limitCenteredPriceInverseDensity L w|
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) ∧
    (Integrable (fun w => S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun j => ∫ w, |S.centeredPriceShift (L.index j) w*S.centeredPriceDensity (L.index j) w-
        S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w|
          ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) := by
  have hF := (S.limit_flux_integrable_nonnegative hg L.index L.strict_index
    L.density L.strong L.nonnegative L.support).1
  have hFt := S.actual_calibrated_flux_L1_tendsto hg L.index L.strict_index
    L.density L.strong L.nonnegative L.support
  have hh := S.actual_centered_price_coefficients_L1 hg L
  refine ⟨⟨associated_to_rect_integrable _ _ _ _ hF,?_⟩,
    ⟨associated_to_rect_integrable _ _ _ _ hh.1.1,?_⟩,
    ⟨associated_to_rect_integrable _ _ _ _ hh.2.1,?_⟩⟩
  · exact associated_to_rect_L1 _ _ _ _ _ hFt
  · exact associated_to_rect_L1 _ _ _ _ _ hh.1.2
  · exact associated_to_rect_L1 _ _ _ _ _ hh.2.2
end ClassicalSelectedFiniteDensitySequence
end
end LSV
