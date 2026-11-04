import LSV.BVRepresentativeBounds

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The same base-point primitive corrects entropy on the entire open
interval; the base point is interior, so no source integral at zero is needed. -/
theorem global_entropy_correction_antitone (H D : ℝ → ℝ) (l r p : ℝ)
    (hp : p∈Ioo l r)
    (hD : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable D volume u v)
    (hi : ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t → H t-H s≤∫ x in s..t, D x) :
    AntitoneOn (fun t => H t-(∫ x in p..t, D x)) (Ioo l r) := by
  have hint : ∀ x∈Ioo l r, IntervalIntegrable D volume p x := by
    intro x hx
    rcases le_total p x with hpx|hxp
    · exact hD p x hp.1 hpx hx.2
    · exact (hD x p hx.1 hxp hp.2).symm
  intro s hs t ht hst
  have hd := intervalIntegral.integral_interval_sub_left (hint t ht) (hint s hs)
  have hh := hi s hs t ht hst
  linarith

/-- Extended traces belong to the corrected global representative, including
when the original source behaves like 1/t near the point initial condition. -/
theorem global_corrected_entropy_endpoint_traces (H D : ℝ → ℝ) (l r p : ℝ)
    (hlr : l<r) (hp : p∈Ioo l r)
    (hD : ∀ u v, l<u → u≤v → v<r → IntervalIntegrable D volume u v)
    (hi : ∀ s∈Ioo l r, ∀ t∈Ioo l r, s≤t → H t-H s≤∫ x in s..t, D x) :
    ∃ L R : EReal,
      Tendsto (fun t => ((H t-(∫ x in p..t, D x):ℝ):EReal)) (𝓝[>] l) (𝓝 L) ∧
      Tendsto (fun t => ((H t-(∫ x in p..t, D x):ℝ):EReal)) (𝓝[<] r) (𝓝 R) :=
  corrected_entropy_extended_traces _ l r hlr
    (global_entropy_correction_antitone H D l r p hp hD hi)
end
end LSV
