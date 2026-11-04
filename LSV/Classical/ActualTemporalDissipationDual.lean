import LSV.Classical.ActualEntropySourceConnection
import LSV.ActualTemporalDissipationDual
import LSV.Classical.OriginalPeriodicExistence
import LSV.PeriodicDissipationDualData
import LSV.Classical.ActualTotalDissipationIdentification

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- These packages are CONSTRUCTED from already proved actual coefficient
integrabilities. They add no analytic assumptions to the LSV construction. -/
def finiteDualData (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    PeriodicDissipationDualData g.T g.initial.Lx g.initial.Ly where
  p := S.density n
  F := S.centeredPriceDensity n
  B := fun w => S.centeredPriceShift n w*S.centeredPriceDensity n w
  cx := S.centeredPriceInverseDensity n
  cy := S.factorInverseDensity n
  ip := S.density_active_rect_integrable n
  iF := S.centeredPriceDensity_integrable hg n
  iB := S.centeredPriceShiftFlux_integrable hg n
  icx := S.centeredPriceInverseDensity_integrable hg n
  icy := S.factorInverseDensity_integrable hg n

def limitDualData (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    PeriodicDissipationDualData g.T g.initial.Lx g.initial.Ly where
  p := L.density
  F := S.limitCenteredPriceDensity L
  B := fun w => S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w
  cx := S.limitCenteredPriceInverseDensity L
  cy := S.limitFactorInverseDensity L
  ip := (S.actual_density_active_rect_L1 L).1
  iF := (S.actual_centered_price_fields_L1 hg L).1.1
  iB := (S.actual_centered_price_fields_L1 hg L).2.2.1
  icx := (S.actual_centered_price_fields_L1 hg L).2.1.1
  icy := (S.actual_factor_inverse_density_L1 hg L).1

theorem actual_weighted_dual_tendsto (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : scalarCompactTests)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    Tendsto (fun j => (S.finiteDualData hg (L.index j)).weightedDual φ Ψ)
      atTop (𝓝 ((S.limitDualData hg L).weightedDual φ Ψ)) := by
  have hp := S.actual_density_active_rect_L1 L
  have hx := S.actual_centered_price_fields_L1 hg L
  have hy := S.actual_factor_inverse_density_L1 hg L
  exact (S.limitDualData hg L).weightedDual_tendsto (fun j => S.finiteDualData hg (L.index j))
    hp.2.2 hx.1.2 hx.2.2.2 hx.2.1.2 hy.2.2 φ Ψ

theorem finite_time_dual_slice (hg : g.SmoothFactorTimeProfile) (n : ℕ)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫ z, (S.finiteDualData hg n).density Ψ (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
        S.totalDissipationTimeDual n Ψ t := by
  let d := S.finiteDualData hg n
  filter_upwards [(d.term_integrable Ψ 0).prod_right_ae,(d.term_integrable Ψ 1).prod_right_ae,
    (d.term_integrable Ψ 2).prod_right_ae,(d.term_integrable Ψ 3).prod_right_ae,
    (d.term_integrable Ψ 4).prod_right_ae] with t h0 h1 h2 h3 h4
  exact fiveDualDensity_integral (fun z => d.term Ψ 0 (t,z)) (fun z => d.term Ψ 1 (t,z))
    (fun z => d.term Ψ 2 (t,z)) (fun z => d.term Ψ 3 (t,z)) (fun z => d.term Ψ 4 (t,z)) h0 h1 h2 h3 h4

theorem finite_weighted_dual_time_integral (hg : g.SmoothFactorTimeProfile) (n : ℕ)
    (φ : scalarCompactTests)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    (S.finiteDualData hg n).weightedDual φ Ψ=
      ∫ t, φ t*S.totalDissipationTimeDual n Ψ t ∂activeTimeMeasure g.T := by
  have hi := (S.finiteDualData hg n).weighted_density_integrable φ Ψ
  unfold PeriodicDissipationDualData.weightedDual activeRectMeasure
  erw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [S.finite_time_dual_slice hg n Ψ] with t ht
  rw [integral_const_mul,ht]

theorem actual_weighted_dual_entropy_bound (hg : g.SmoothFactorTimeProfile) (n : ℕ)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) (hp : ∀ t, 0≤φ t)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    (S.finiteDualData hg n).weightedDual φ Ψ≤∫ t, φ t*S.entropyDissipation n t := by
  obtain ⟨hi,hb,_⟩ := S.actual_total_dissipation_time_dual hg n Ψ
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hbφ : ∀ᵐ t ∂activeTimeMeasure g.T, ‖φ t‖≤C := ae_of_all _ hC
  have hiQ : Integrable (fun t => φ t*S.totalDissipationTimeDual n Ψ t) (activeTimeMeasure g.T) :=
    hi.bdd_mul φ.property.1.continuous.aestronglyMeasurable hbφ
  have hiE : Integrable (S.entropyDissipation n) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hiφE : Integrable (fun t => φ t*S.entropyDissipation n t) (activeTimeMeasure g.T) :=
    hiE.bdd_mul φ.property.1.continuous.aestronglyMeasurable hbφ
  rw [S.finite_weighted_dual_time_integral hg n φ Ψ]
  have he : (∫ t, φ t*S.entropyDissipation n t)=
      ∫ t, φ t*S.entropyDissipation n t ∂activeTimeMeasure g.T := by
    simp_rw [mul_comm (φ _) (S.entropyDissipation n _)]
    rw [scalar_supported_integral_eq_interval _ _ 0 g.T g.positive_T.le
      ((subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self)),
      intervalIntegral.integral_of_le g.positive_T.le]
    rfl
  rw [he]
  exact integral_mono_ae hiQ hiφE (hb.mono (fun t ht => mul_le_mul_of_nonneg_left ht (hp t)))

/-- Both formerly explicit hQ and hdual are now discharged for EVERY
nonnegative compact temporal test. This theorem has no dual-limit premises. -/
theorem actual_entropy_weighted_variational (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) (hp : ∀ t, 0≤φ t) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
      ((1-g.rhoStar)/8)*sSup (range ((S.limitDualData hg L).weightedDual φ))≤
        ∫ t, φ t*S.limitEntropySource L t :=
  S.selected_variational_limit_with_identified_sources hg L φ hs hp
    (fun j => (S.finiteDualData hg (L.index j)).weightedDual φ)
    ((S.limitDualData hg L).weightedDual φ) (S.actual_weighted_dual_tendsto hg L φ)
    (fun j => S.actual_weighted_dual_entropy_bound hg (L.index j) φ hs hp)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
