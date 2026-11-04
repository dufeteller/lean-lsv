import LSV.ActualExponentialEntropyBV

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A distributional inequality for a continuous scalar moment gives its
integrated inequality at every pair of interior times. Continuity fixes
the representative, so no new BV representative is supplied as a premise. -/
theorem continuous_weak_moment_integrated
    (M D : ℝ → ℝ) (l r : ℝ) (hlr : l<r) (hM : Continuous M)
    (hD : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable D volume u v)
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ)⊆Ioo l r →
      (∀ t, 0≤φ t) → -(∫ t, M t*deriv (φ : ℝ → ℝ) t)≤∫ t, D t*φ t) :
    ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t → M t-M s≤∫ x in s..t, D x := by
  obtain ⟨H,he,hBV,hr,hi⟩ := distribution_energy_global_BV M (fun _ => 0) D l r 0 hlr
    (fun u v _ _ _ => hM.integrableOn_Icc)
    (fun u v _ _ _ => intervalIntegrable_const) hD (by
      intro φ hs hp
      simpa only [mul_zero,sub_zero] using hw φ hs hp)
  have hident := right_continuous_representative_unique_on_open M H l r he
    (fun t _ => hM.continuousAt.continuousWithinAt) hr
  intro s hs t ht hst
  have hh := hi s hs t ht hst
  rw [← hident s hs,← hident t ht] at hh
  simpa only [zero_mul,add_zero] using hh

/-- The weak equality gives the full evolution formula for the same
continuous moment, by applying the preceding inequality in both signs. -/
theorem continuous_weak_moment_evolution
    (M D : ℝ → ℝ) (l r : ℝ) (hlr : l<r) (hM : Continuous M)
    (hD : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable D volume u v)
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ)⊆Ioo l r →
      -(∫ t, M t*deriv (φ : ℝ → ℝ) t)=∫ t, D t*φ t) :
    ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t → M t-M s=∫ x in s..t, D x := by
  have hu := continuous_weak_moment_integrated M D l r hlr hM hD
    (fun φ hs _ => (hw φ hs).le)
  have hl := continuous_weak_moment_integrated (fun t => -M t) (fun t => -D t)
    l r hlr hM.neg (fun u v hu huv hv => (hD u v hu huv hv).neg) (by
      intro φ hs _
      simp only [neg_mul,integral_neg,neg_neg]
      linarith [hw φ hs])
  intro s hs t ht hst
  have hh := hl s hs t ht hst
  rw [intervalIntegral.integral_neg] at hh
  linarith [hu s hs t ht hst]

/-- A nonpositive distributional source makes the original continuous
moment nonincreasing. This is the final scalar step of a Lyapunov test. -/
theorem continuous_weak_moment_nonincreasing
    (M D : ℝ → ℝ) (l r : ℝ) (hlr : l<r) (hM : Continuous M)
    (hD : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable D volume u v)
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ)⊆Ioo l r →
      (∀ t, 0≤φ t) → -(∫ t, M t*deriv (φ : ℝ → ℝ) t)≤∫ t, D t*φ t)
    (hD0 : ∀ᵐ t, t∈Ioo l r → D t≤0) : AntitoneOn M (Ioo l r) := by
  intro s hs t ht hst
  have hh := continuous_weak_moment_integrated M D l r hlr hM hD hw s hs t ht hst
  have hi : (∫ x in s..t, D x)≤0 := by
    rw [intervalIntegral.integral_of_le hst]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hD0,ae_restrict_mem measurableSet_Ioc] with x hx hxt
    exact hx ⟨hs.1.trans hxt.1,hxt.2.trans_lt ht.2⟩
  linarith

/-- An interior evolution formula extends to the true initial and terminal
times by continuity. Only integrability of the source up to the endpoints
is needed. -/
theorem continuous_moment_evolution_initial_trace
    (M D : ℝ → ℝ) (T : ℝ) (hT : 0<T) (hM : Continuous M)
    (hD : IntervalIntegrable D volume 0 T)
    (he : ∀ s∈Ioo 0 T, ∀ t∈Ioo 0 T, s≤t → M t-M s=∫ x in s..t, D x) :
    ∀ t∈Icc 0 T, M t-M 0=∫ x in 0..t, D x := by
  let P := fun t => ∫ x in 0..t, D x
  have h0 : (0:ℝ)∈uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨le_rfl,hT.le⟩
  have hPc : ContinuousOn P (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using
      (hD.absolutelyContinuousOnInterval_intervalIntegral h0).continuousOn
  let c := T/2
  have hc : c∈Ioo 0 T := by dsimp [c]; constructor <;> linarith
  have hdiff (s t : ℝ) (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
      P t-P s=∫ x in s..t, D x := by
    have hsI : s∈uIcc 0 T := by simpa [uIcc_of_le hT.le] using hs
    have htI : t∈uIcc 0 T := by simpa [uIcc_of_le hT.le] using ht
    exact intervalIntegral.integral_interval_sub_left
      (hD.mono_set (uIcc_subset_uIcc_left htI))
      (hD.mono_set (uIcc_subset_uIcc_left hsI))
  have hconstant : EqOn (fun t => M t-P t) (fun _ => M c-P c) (Ioo 0 T) := by
    intro t ht
    by_cases hct : c≤t
    · have hinc := he c hc t ht hct
      have hp := hdiff c t ⟨hc.1.le,hc.2.le⟩ ⟨ht.1.le,ht.2.le⟩
      linarith
    · have hinc := he t ht c hc (le_of_not_ge hct)
      have hp := hdiff t c ⟨ht.1.le,ht.2.le⟩ ⟨hc.1.le,hc.2.le⟩
      linarith
  have hclosed : EqOn (fun t => M t-P t) (fun _ => M c-P c) (Icc 0 T) :=
    hconstant.of_subset_closure (hM.continuousOn.sub hPc) continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo (ne_of_lt hT)])
  have hinit := hclosed (x:=0) ⟨le_rfl,hT.le⟩
  simp only [P,intervalIntegral.integral_same,sub_zero] at hinit
  intro t ht
  have hh := hclosed ht
  change M t-(∫ x in 0..t, D x)=_ at hh
  linarith
end
end LSV
