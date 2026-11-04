import LSV.ActualTemporalEntropyDissipation
import LSV.BVRepresentativeBounds

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- Compact interval integrability is derived from the actual active-time
L1 budget; it is not a new premise on a selected weak solution. -/
theorem active_time_integrableOn_Icc {T : ℝ} {F : ℝ → ℝ}
    (h : Integrable F (activeTimeMeasure T)) (u v : ℝ) (hu : 0<u) (hv : v≤T) :
    IntegrableOn F (Icc u v) volume := by
  change IntegrableOn F (Ioc 0 T) volume at h
  exact h.mono_set (fun _ hx => ⟨hu.trans_le hx.1,hx.2.trans hv⟩)

theorem active_time_intervalIntegrable {T : ℝ} {F : ℝ → ℝ}
    (h : Integrable F (activeTimeMeasure T)) (u v : ℝ) (hu : 0<u) (huv : u≤v) (hv : v≤T) :
    IntervalIntegrable F volume u v :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (active_time_integrableOn_Icc h u v hu hv)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

theorem actual_limit_entropy_source_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitEntropySource L) (activeTimeMeasure g.T) := by
  have hH : Integrable (S.limitEntropyHSource L) (activeTimeMeasure g.T) :=
    (S.actual_entropyH_source_time_L1 hg L).1.mono_measure Measure.restrict_le_self
  have hJ := (S.actual_entropyJ_source_time_L1 hg L).1
  have hX := (S.actual_entropyHx_source_time_L1 hg L).1
  exact (((hH.const_mul 2).add (hJ.div_const 2)).add (hX.div_const 2)).div_const (1-g.rhoStar)

/-- The original finite relative entropy has its probability lower bound
on every actual time cell, with the unnormalised factor period retained. -/
theorem selected_entropy_lower (n : ℕ) :
    ∀ᵐ t ∂activeTimeMeasure g.T, -Real.log g.initial.Ly≤S.entropy n t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hc : t∈Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ hc
  let d := (S.trajectory n).D i.succ
  have hprof := (S.trajectory n).profile i.succ
  have hm : (∫ x in Icc 0 d.Lx, d.q x)=1 := by
    rw [hprof.1,hprof.2.2]
    exact g.mass_q _ (g.time_mem (n+1) (Nat.succ_pos n) i.succ)
  have hb := d.shiftedConditionalEntropy_nonnegative
  dsimp only [TorusLSVData.shiftedConditionalEntropy] at hb
  rw [hm,hprof.2.1,one_mul] at hb
  have he : S.entropy n t=d.conditionalEntropy :=
    finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t hi
  change 0≤d.conditionalEntropy+Real.log g.initial.Ly at hb
  rw [he]
  linarith

/-- The entropy lower bound for the ACTUAL limit is derived from the
already proved L1 entropy convergence, not assumed for that density. -/
theorem actual_limit_entropy_lower (L : S.StrongDensityLimit) :
    ∀ᵐ t ∂activeTimeMeasure g.T, -Real.log g.initial.Ly≤S.limitConditionalEntropy L t := by
  have hh := S.actual_conditional_entropy_time_L1 L
  have hi (j : ℕ) : Integrable (S.entropy (L.index j)) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  obtain ⟨k,_,hk⟩ := exists_subsequence_ae_of_L1 (fun j => S.entropy (L.index j))
    (S.limitConditionalEntropy L) hi hh.1 hh.2
  filter_upwards [ae_all_iff.mpr (fun j => S.selected_entropy_lower (L.index (k j))),hk] with t ht hlim
  exact ge_of_tendsto hlim (Eventually.of_forall ht)

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

def correctedSource (t : ℝ) : ℝ := S.limitEntropySource L t-((1-g.rhoStar)/8)*r.timeEnergy t

theorem correctedSource_integrable (hg : g.SmoothFactorTimeProfile) :
    Integrable r.correctedSource (activeTimeMeasure g.T) :=
  (S.actual_limit_entropy_source_integrable hg L).sub (r.timeEnergy_integrable.const_mul _)

/-- The actual entropy inequality is put into the precise distributional
form needed by BV construction, with all test-product integrabilities derived. -/
theorem actual_entropy_distribution (hg : g.SmoothFactorTimeProfile)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) (hp : ∀ t, 0≤φ t) :
    -(∫ t, S.limitConditionalEntropy L t*deriv (φ : ℝ → ℝ) t)≤∫ t, r.correctedSource t*φ t := by
  have hh := r.entropy_temporal_integral hg φ hs hp
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hb : ∀ᵐ t ∂activeTimeMeasure g.T, ‖φ t‖≤C := ae_of_all _ hC
  have hiF := (S.actual_limit_entropy_source_integrable hg L).mul_bdd φ.property.1.continuous.aestronglyMeasurable hb
  have hiA := r.timeEnergy_integrable.mul_bdd φ.property.1.continuous.aestronglyMeasurable hb
  have hlocal (F : ℝ → ℝ) : (∫ t, F t*φ t)=∫ t, F t*φ t ∂activeTimeMeasure g.T := by
    rw [scalar_supported_integral_eq_interval F _ 0 g.T g.positive_T.le
      ((subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self)),intervalIntegral.integral_of_le g.positive_T.le]
    rfl
  have he : (∫ t, r.correctedSource t*φ t)=
      (∫ t, φ t*S.limitEntropySource L t)-((1-g.rhoStar)/8)*(∫ t, φ t*r.timeEnergy t ∂activeTimeMeasure g.T) := by
    rw [hlocal]
    dsimp only [correctedSource]
    simp_rw [sub_mul,mul_assoc]
    rw [integral_sub hiF (hiA.const_mul _),integral_const_mul,← hlocal]
    simp_rw [mul_comm (φ _)]
  rw [he]
  simp_rw [mul_comm (deriv (φ : ℝ → ℝ) _)] at hh
  linarith

/-- ONE actual right-continuous BV entropy representative on the whole
open time interval, with the integrated dissipation between EVERY pair of
interior times. No BV representative or local L1 hypothesis is supplied. -/
theorem actual_entropy_BV (hg : g.SmoothFactorTimeProfile) :
    ∃ H : ℝ → ℝ, S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 g.T)] H ∧
      LocallyBoundedVariationOn H (Ioo 0 g.T) ∧
      (∀ t∈Ioo 0 g.T, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Ioo 0 g.T, ∀ t∈Ioo 0 g.T, s≤t →
        H t-H s+((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x)≤∫ x in s..t, S.limitEntropySource L x) := by
  exact distribution_energy_global_BV (S.limitConditionalEntropy L) r.timeEnergy (S.limitEntropySource L)
    0 g.T ((1-g.rhoStar)/8) g.positive_T
    (fun u v hu huv hv => active_time_integrableOn_Icc (S.actual_conditional_entropy_time_L1 L).1 u v hu hv.le)
    (fun u v hu huv hv => active_time_intervalIntegrable r.timeEnergy_integrable u v hu huv hv.le)
    (fun u v hu huv hv => active_time_intervalIntegrable (S.actual_limit_entropy_source_integrable hg L) u v hu huv hv.le)
    (r.actual_entropy_distribution hg)
end DissipationRepresentative
end SelectedFiniteDensitySequence
end
end LSV
