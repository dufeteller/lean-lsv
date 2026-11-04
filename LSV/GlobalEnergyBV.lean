import LSV.BVEntropyEndpointTraces

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Global energy representative, derived from the distributional inequality.
No uniform-in-time bound or integrability at the initial point is required. -/
theorem distribution_energy_global_BV
    (E A f : ℝ → ℝ) (l r c : ℝ) (hlr : l<r)
    (hE : ∀ u v, l<u → u≤v → v<r → IntegrableOn E (Icc u v) volume)
    (hA : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable A volume u v)
    (hf : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable f volume u v)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∀ t, 0≤φ t) → -(∫ t, E t*deriv (φ : ℝ → ℝ) t) ≤
        ∫ t, (f t-c*A t)*φ t) :
    ∃ H : ℝ → ℝ, E =ᵐ[volume.restrict (Ioo l r)] H ∧
      LocallyBoundedVariationOn H (Ioo l r) ∧
      (∀ t∈Ioo l r, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t →
        H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x) := by
  obtain ⟨H,he,hBV,hr,hi⟩ := distribution_entropy_global_BV E (fun t => f t-c*A t)
    l r hlr hE (fun u v hu huv hv => (hf u v hu huv hv).sub ((hA u v hu huv hv).const_mul c)) hweak
  refine ⟨H,he,hBV,hr,?_⟩
  intro s hs t ht hst
  have h1 := hi s hs t ht hst
  rw [intervalIntegral.integral_sub (hf s t hs.1 hst ht.2)
    ((hA s t hs.1 hst ht.2).const_mul c),intervalIntegral.integral_const_mul] at h1
  linarith

/-- The BV comparison now applies to the SAME global entropy representative,
rather than to separate representatives for different pairs of times. -/
theorem global_entropy_BV_threshold_comparison
    (H A f : ℝ → ℝ) (l r a b c Q threshold : ℝ)
    (ha : a∈Ioo l r) (hb : b∈Ioo l r) (hab : a<b)
    (hc : 0<c) (hQ : 0<Q)
    (hBV : LocallyBoundedVariationOn H (Ioo l r))
    (hA : IntervalIntegrable A volume a b) (hf : IntervalIntegrable f volume a b)
    (hA0 : ∀ᵐ t, t∈Icc a b → 0≤A t)
    (hf0 : ∀ᵐ t, t∈Icc a b → 0≤f t)
    (hi : ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t →
      H t-H s+c*(∫ x in s..t, A x) ≤ ∫ x in s..t, f x)
    (hcoercive : ∀ᵐ t, t∈Icc a b → threshold≤H t → Real.exp (2*H t)≤Q*A t) :
    H b ≤ (∫ t in a..b, f t)+max threshold (-1/2*Real.log (2*(c/Q)*(b-a))) := by
  have hsub : Icc a b ⊆ Ioo l r := by
    intro t ht; exact ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
  have hB : BoundedVariationOn H (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    have hh := hBV a b ha hb
    rwa [inter_eq_right.mpr hsub] at hh
  exact entropy_entry_threshold_from_energy_BV H A f a b c Q threshold hab hc hQ hB hA hf
    hA0 hf0 (fun s hs t ht hst => hi s (hsub hs) t (hsub ht) hst) hcoercive
end
end LSV
