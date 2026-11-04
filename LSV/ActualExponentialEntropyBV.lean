import LSV.ActualExponentialEntropyDistribution
import LSV.ActualEntropyBVTraces
import LSV.BVEntropyEnergyEntry

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- A right-continuous representative is unique at every interior point,
not only almost everywhere. -/
theorem right_continuous_representative_unique_on_open (F G : ℝ → ℝ) (l r : ℝ)
    (he : F =ᵐ[volume.restrict (Ioo l r)] G)
    (hF : ∀ t∈Ioo l r, ContinuousWithinAt F (Ici t) t)
    (hG : ∀ t∈Ioo l r, ContinuousWithinAt G (Ici t) t) :
    ∀ t∈Ioo l r, F t=G t := by
  intro t ht
  have h1 := right_continuous_lower_of_ae (fun x => F x-G x) l r 0 t ht
    ((hF t ht).sub (hG t ht)) (he.mono (fun x hx => by rw [hx]; simp))
  have h2 := right_continuous_lower_of_ae (fun x => G x-F x) l r 0 t ht
    ((hG t ht).sub (hF t ht)) (he.mono (fun x hx => by rw [hx]; simp))
  linarith

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def exponentialEntryForcing (L : S.StrongDensityLimit) (Q : ℝ) (t : ℝ) : ℝ :=
  |S.limitEntropySource L t|+((1-g.rhoStar)/8)/Q

theorem exponentialEntryForcing_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Q : ℝ) :
    Integrable (S.exponentialEntryForcing L Q) (activeTimeMeasure g.T) :=
  (S.actual_limit_entropy_source_integrable hg L).abs.add (integrable_const _)

/-- The nonlinear damping inequality has a genuine BV representative and
an all-pairs entry estimate, without a starting entropy bound. The forcing
is explicitly |source|+c/Q, and no weak-gradient coercivity is presumed. -/
theorem actual_exponential_entropy_BV_entry (hg : g.SmoothFactorTimeProfile)
    (hL : 1≤g.initial.Ly) (L : S.StrongDensityLimit) :
    ∃ Q : ℝ, 0<Q ∧ ∃ H : ℝ → ℝ,
      S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 g.T)] H ∧
      LocallyBoundedVariationOn H (Ioo 0 g.T) ∧
      (∀ t∈Ioo 0 g.T, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Ioo 0 g.T, ∀ t∈Ioo 0 g.T, s≤t →
        H t-H s+(((1-g.rhoStar)/8)/(4*Q))*(∫ x in s..t, Real.exp (2*S.limitConditionalEntropy L x))≤
          ∫ x in s..t, S.exponentialEntryForcing L Q x) ∧
      (∀ a b : ℝ, 0<a → a<b → b<g.T →
        H b≤(∫ x in a..b, S.exponentialEntryForcing L Q x)-
          1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(b-a))) := by
  obtain ⟨Q,hQ,hdistribution⟩ := S.actual_exponential_entropy_distribution hg hL L
  let E := S.limitConditionalEntropy L
  let A := fun t => Real.exp (2*E t)
  let f := S.exponentialEntryForcing L Q
  let k := ((1-g.rhoStar)/8)/(4*Q)
  have hk : 0<k := div_pos (by linarith [g.rhoStar_lt_one]) (by positivity)
  have hEi := (S.actual_conditional_entropy_time_L1 L).1
  have hAi := S.actual_limit_exponential_entropy_integrable hg hL L
  have hfi := S.exponentialEntryForcing_integrable hg L Q
  have hweak (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T)
      (hp : ∀ t, 0≤φ t) : -(∫ t, E t*deriv (φ : ℝ → ℝ) t)≤∫ t, (f t-k*A t)*φ t := by
    let μ := activeTimeMeasure g.T
    obtain ⟨M,hM⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
    have hmφ : AEStronglyMeasurable (φ : ℝ → ℝ) μ := φ.property.1.continuous.aestronglyMeasurable
    have hbφ : ∀ᵐ t ∂μ, ‖φ t‖≤M := ae_of_all _ hM
    have hiS := (S.actual_limit_entropy_source_integrable hg L).mul_bdd hmφ hbφ
    have hiabs := (S.actual_limit_entropy_source_integrable hg L).abs.mul_bdd hmφ hbφ
    have hiA := hAi.mul_bdd hmφ hbφ
    have hiφ : Integrable (φ : ℝ → ℝ) μ := (integrable_const M).mono' hmφ hbφ
    have hlocal (F : ℝ → ℝ) : (∫ t, F t*φ t)=∫ t, F t*φ t ∂μ := by
      rw [scalar_supported_integral_eq_interval F _ 0 g.T g.positive_T.le
        ((subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self)),intervalIntegral.integral_of_le g.positive_T.le]
      rfl
    have hsrc : (∫ t, S.limitEntropySource L t*φ t)≤∫ t, |S.limitEntropySource L t| *φ t := by
      rw [hlocal,hlocal]
      exact integral_mono_ae hiS hiabs (ae_of_all _ (fun t =>
        mul_le_mul_of_nonneg_right (le_abs_self _) (hp t)))
    have he : (∫ t, (f t-k*A t)*φ t)=
        (∫ t, |S.limitEntropySource L t| *φ t)+
          (((1-g.rhoStar)/8)/Q)*(∫ t, φ t ∂μ)-k*(∫ t, φ t*A t ∂μ) := by
      rw [hlocal]
      have hform : (fun t => (f t-k*A t)*φ t)=
          (fun t => |S.limitEntropySource L t| *φ t+(((1-g.rhoStar)/8)/Q)*φ t-k*(A t*φ t)) := by
        funext t; dsimp [f,exponentialEntryForcing]; ring
      erw [hform,integral_sub (hiabs.add (hiφ.const_mul (((1-g.rhoStar)/8)/Q))) (hiA.const_mul k),
        integral_add hiabs (hiφ.const_mul (((1-g.rhoStar)/8)/Q)),integral_const_mul,integral_const_mul,← hlocal]
      congr 1
      apply congrArg (fun z : ℝ => k*z)
      apply integral_congr_ae
      exact ae_of_all _ (fun t => mul_comm _ _)
    have hh := hdistribution φ hs hp
    simp_rw [mul_comm (deriv (φ : ℝ → ℝ) _),mul_comm (φ _) (S.limitEntropySource L _)] at hh
    rw [he]
    change -(∫ t, E t*deriv (φ : ℝ → ℝ) t)+k*(∫ t, φ t*A t ∂μ)≤
      (∫ t, S.limitEntropySource L t*φ t)+(((1-g.rhoStar)/8)/Q)*(∫ t, φ t ∂μ) at hh
    linarith
  obtain ⟨H,he,hBV,hr,hi⟩ := distribution_energy_global_BV E A f 0 g.T k g.positive_T
    (fun u v hu huv hv => active_time_integrableOn_Icc hEi u v hu hv.le)
    (fun u v hu huv hv => active_time_intervalIntegrable hAi u v hu huv hv.le)
    (fun u v hu huv hv => active_time_intervalIntegrable hfi u v hu huv hv.le) hweak
  refine ⟨Q,hQ,H,he,hBV,hr,hi,?_⟩
  intro a b ha hab hb
  have hsub : Icc a b⊆Ioo 0 g.T := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hB : BoundedVariationOn H (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    have hh := hBV a b ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩
    rwa [inter_eq_right.mpr hsub] at hh
  have hcov : ∀ᵐ t, t∈Icc a b → Real.exp (2*H t)≤(1:ℝ)*A t := by
    have he' := ae_restrict_of_ae_restrict_of_subset hsub he
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [he'] with t ht
    dsimp [A]; rw [ht]; simp
  have hforce0 : ∀ᵐ t, t∈Icc a b → 0≤f t := ae_of_all _ (fun t _ => by
    dsimp [f,exponentialEntryForcing]
    exact add_nonneg (abs_nonneg _) (div_nonneg (by linarith [g.rhoStar_lt_one]) hQ.le))
  have hh := entropy_entry_from_energy_BV H A f a b k 1 hab hk (by norm_num) hB
    (active_time_intervalIntegrable hAi a b ha hab.le hb.le)
    (active_time_intervalIntegrable hfi a b ha hab.le hb.le) hforce0
    (fun s hs t ht hst => hi s (hsub hs) t (hsub ht) hst) hcov
  simpa only [div_one] using hh
end SelectedFiniteDensitySequence
end
end LSV
