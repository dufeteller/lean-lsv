import LSV.WeakTorusEntropyTestDensity
import LSV.CoordinatePeriodization
import LSV.PeriodicSpaceTimeTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Compact support strictly inside a coordinate slab leaves a positive
margin to both joins of its periodic extension. -/
theorem compact_support_coordinate_margin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : HasCompactSupport f) (c : E →L[ℝ] ℝ)
    (L : ℝ) (hL : 0<L) (hs : tsupport f ⊆ {z | c z ∈ Ioo 0 L}) :
    ∃ R : ℝ, R<L/2 ∧ ∀ z,R≤|c z-L/2| → f z=0 := by
  classical
  by_cases hn : (tsupport f).Nonempty
  · obtain ⟨z,hz,hmax⟩ := hf.exists_isMaxOn hn
      (show ContinuousOn (fun z => |c z-L/2|) (tsupport f) from
        (c.continuous.sub continuous_const).abs.continuousOn)
    have hz' := hs hz
    have hb : |c z-L/2|<L/2 := abs_lt.mpr ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
    refine ⟨(|c z-L/2|+L/2)/2,by linarith,?_⟩
    intro w hw
    by_contra hne
    have hm : |c w-L/2|≤|c z-L/2| := hmax (subset_tsupport _ hne)
    linarith
  · refine ⟨L/4,by linarith,fun z _ => ?_⟩
    exact image_eq_zero_of_notMem_tsupport (fun hz => hn ⟨z,hz⟩)

/-- A compact smooth test supported inside one cell has a smooth periodic
replacement, equal on a neighbourhood of every point of the closed cell. -/
theorem smooth_periodic_coordinate_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (c : E →L[ℝ] ℝ) (e : E) (he : c e=1) (L : ℝ) (hL : 0<L)
    (hs : tsupport f ⊆ {z | c z ∈ Ioo 0 L}) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ (∀ z,F (z+L • e)=F z) ∧
      ∀ z,c z∈Icc 0 L → F=ᶠ[𝓝 z] f := by
  obtain ⟨R,hR,hzero⟩ := compact_support_coordinate_margin f hk c L hL hs
  let f₀ : E → ℝ := fun z => f (z+(L/2) • e)
  have h₀ : ContDiff ℝ ∞ f₀ := hf.comp (contDiff_id.add contDiff_const)
  have hz : ∀ z,R≤|c z| → f₀ z=0 := by
    intro z hz
    apply hzero
    simpa only [map_add,map_smul,he,smul_eq_mul,mul_one,add_sub_cancel_right] using hz
  let F₀ := coordinatePeriodization L e f₀
  let F := fun z => F₀ (z-(L/2) • e)
  have hF₀ : ContDiff ℝ ∞ F₀ := coordinatePeriodization_smooth L R hL c e he f₀ h₀ hz
  refine ⟨F,hF₀.comp (contDiff_id.sub contDiff_const),?_,?_⟩
  · intro z
    change F₀ ((z+L • e)-(L/2) • e)=F₀ (z-(L/2) • e)
    rw [show (z+L • e)-(L/2) • e=(z-(L/2) • e)+L • e by abel]
    exact coordinatePeriodization_translate L e f₀ _
  · intro z hzcell
    have hm : |c (z-(L/2) • e)|+R<L := by
      simp only [map_sub,map_smul,he,smul_eq_mul,mul_one]
      have hh : |c z-L/2|≤L/2 := abs_le.mpr ⟨by linarith [hzcell.1],by linarith [hzcell.2]⟩
      linarith
    have heq := coordinatePeriodization_eventuallyEq L R hL c e he f₀ hz (z-(L/2) • e) hm
    have hc : Tendsto (fun w : E => w-(L/2) • e) (𝓝 z) (𝓝 (z-(L/2) • e)) :=
      (continuous_id.sub continuous_const).tendsto z
    filter_upwards [heq.comp_tendsto hc] with w hw
    change F₀ (w-(L/2) • e)=f w
    simpa only [Function.comp_def,F₀,f₀,sub_add_cancel] using hw

end
end LSV
