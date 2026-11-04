import LSV.BVEntropyTerminalExtension

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Global distributional entropy with its UNIQUE finite terminal trace.
The only endpoint budget is L1 of D on every positive-time [u,T]; no source
integral or finite entropy is required at the initial endpoint l. -/
theorem distribution_entropy_global_with_terminal_trace
    (E D : ℝ → ℝ) (l T m : ℝ) (hlT : l<T)
    (hE : ∀ u v, l<u → u≤v → v<T → IntegrableOn E (Icc u v) volume)
    (hDend : ∀ u, l<u → u<T → IntervalIntegrable D volume u T)
    (hlower : ∀ᵐ t ∂volume.restrict (Ioo l T), m≤E t)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l T →
      (∀ t, 0≤φ t) → -(∫ t, E t*deriv (φ : ℝ → ℝ) t) ≤ ∫ t, D t*φ t) :
    ∃ (H : ℝ → ℝ) (hT : ℝ),
      E =ᵐ[volume.restrict (Ioo l T)] H ∧
      LocallyBoundedVariationOn H (Ioo l T) ∧
      (∀ t∈Ioo l T, ContinuousWithinAt H (Ici t) t) ∧
      (∀ s∈Ioo l T, ∀ t∈Ioo l T, s≤t → H t-H s≤∫ x in s..t, D x) ∧
      Tendsto H (𝓝[<] T) (𝓝 hT) ∧
      ContinuousWithinAt (Function.update H T hT) (Iic T) T ∧
      (∀ s, l<s → s≤T → BoundedVariationOn (Function.update H T hT) (Icc s T)) ∧
      (∀ s∈Ioc l T, ∀ t∈Ioc l T, s≤t →
        Function.update H T hT t-Function.update H T hT s≤∫ x in s..t, D x) := by
  have hD : ∀ u v, l<u → u≤v → v<T → IntervalIntegrable D volume u v := by
    intro u v hu huv hv
    have h := hDend u hu (huv.trans_lt hv)
    have hvm : v∈uIcc u T := by rw [uIcc_of_le (huv.trans hv.le)]; exact ⟨huv,hv.le⟩
    exact h.mono_set (uIcc_subset_uIcc_left hvm)
  obtain ⟨H,he,hBV,hr,hi⟩ := distribution_entropy_global_BV E D l T hlT hE hD hweak
  let a := (l+T)/2
  have hla : l<a := by dsimp [a]; linarith
  have haT : a<T := by dsimp [a]; linarith
  obtain ⟨hT,hlim,hterm⟩ := global_entropy_terminal_trace_of_ae_bound E H D l a T m
    hla haT he hlower hr (hDend a hla haT) hi
  have htermAll : ∀ s∈Ioo l T, hT-H s≤∫ x in s..T, D x := by
    intro s hs
    let b := (l+s)/2
    have hlb : l<b := by dsimp [b]; linarith [hs.1]
    have hbs : b<s := by dsimp [b]; linarith [hs.1]
    have hbT : b<T := hbs.trans hs.2
    obtain ⟨hT',hlim',hh⟩ := global_entropy_terminal_trace_of_ae_bound E H D l b T m
      hlb hbT he hlower hr (hDend b hlb hbT) hi
    have heq : hT'=hT := tendsto_nhds_unique hlim' hlim
    simpa only [heq] using hh s ⟨hbs,hs.2⟩
  refine ⟨H,hT,he,hBV,hr,hi,hlim,entropy_terminal_extension_left_continuous H T hT hlim,?_,?_⟩
  · intro s hls hsT
    let b := (l+s)/2
    have hlb : l<b := by dsimp [b]; linarith
    have hbs : b<s := by dsimp [b]; linarith
    have hbT : b<T := hbs.trans_le hsT
    apply entropy_terminal_extension_BV H D b s T hT hbs hsT (hDend b hlb hbT)
    · intro x hx y hy hxy
      exact hi x ⟨hlb.trans hx.1,hx.2⟩ y ⟨hlb.trans hy.1,hy.2⟩ hxy
    · intro x hx
      exact htermAll x ⟨hlb.trans hx.1,hx.2⟩
  · exact entropy_terminal_extension_increments H D l T hT hi htermAll
end
end LSV
