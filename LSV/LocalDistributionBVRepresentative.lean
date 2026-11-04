import LSV.DistributionAntitoneApproximation
import Mathlib.Order.Monotone.Extension
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Local construction of the right-continuous antitone BV representative
from actual smooth positive distribution tests and local L1 only. -/
theorem local_distribution_antitone_representative
    (f : ℝ → ℝ) (l r u v a b : ℝ)
    (hf : IntegrableOn f (Icc u v) volume) (hJ : Icc u v ⊆ Ioo l r)
    (hua : u < a) (hab : a ≤ b) (hbv : b < v)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∀ t, 0 ≤ φ t) → 0 ≤ ∫ t, f t*deriv (φ : ℝ → ℝ) t) :
    ∃ F : ℝ → ℝ, Antitone F ∧
      (∀ t, ContinuousWithinAt F (Ici t) t) ∧
      f =ᵐ[volume.restrict (Icc a b)] F ∧ BoundedVariationOn F (Icc a b) := by
  obtain ⟨S,hS,hm⟩ := distribution_exists_ae_antitone_set f l r u v hf hJ hweak
  have hlpos : (volume : Measure ℝ) (Ioo u a) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hua)).ne'
  have hrpos : (volume : Measure ℝ) (Ioo b v) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbv)).ne'
  obtain ⟨xl,hxl,hxlS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hlpos (ae_restrict_of_ae hS)
  obtain ⟨xr,hxr,hxrS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hrpos (ae_restrict_of_ae hS)
  have hlocal : AntitoneOn f (S ∩ Icc a b) := hm.mono (by
    intro x hx
    exact ⟨hx.1,⟨hua.trans_le hx.2.1,hx.2.2.trans_lt hbv⟩⟩)
  have hlo : BddBelow (f '' (S ∩ Icc a b)) := by
    refine ⟨f xr,?_⟩
    rintro y ⟨x,hx,rfl⟩
    exact hm ⟨hx.1,⟨hua.trans_le hx.2.1,hx.2.2.trans_lt hbv⟩⟩
      ⟨hxrS,⟨hua.trans_le (hab.trans hxr.1.le),hxr.2⟩⟩ (hx.2.2.trans hxr.1.le)
  have hhi : BddAbove (f '' (S ∩ Icc a b)) := by
    refine ⟨f xl,?_⟩
    rintro y ⟨x,hx,rfl⟩
    exact hm ⟨hxlS,⟨hxl.1,hxl.2.trans_le (hab.trans hbv.le)⟩⟩
      ⟨hx.1,⟨hua.trans_le hx.2.1,hx.2.2.trans_lt hbv⟩⟩ (hxl.2.le.trans hx.2.1)
  obtain ⟨G,hG,hFG⟩ := hlocal.exists_antitone_extension hlo hhi
  have hcont : ∀ᵐ t : ℝ, ContinuousAt G t := by
    rw [ae_iff]
    exact hG.countable_not_continuousAt.measure_zero volume
  have hright : ∀ t, ContinuousWithinAt G.rightLim (Ici t) t :=
    fun t => continuousWithinAt_rightLim_Ici (hG.tendsto_rightLim t)
  have he : f =ᵐ[volume.restrict (Icc a b)] G.rightLim := by
    filter_upwards [ae_restrict_of_ae hS,ae_restrict_of_ae hcont,
      ae_restrict_mem measurableSet_Icc] with t htS htc htI
    exact (hFG ⟨htS,htI⟩).trans htc.continuousWithinAt.rightLim_eq.symm
  have hneg : Monotone (fun t => -G.rightLim t) := fun _ _ hxy => neg_le_neg (hG.rightLim hxy)
  have hnBV := (hneg.monotoneOn univ).locallyBoundedVariationOn
  have hL : LipschitzWith 1 (fun x : ℝ => -x) := LipschitzWith.id.neg
  have hBV : LocallyBoundedVariationOn G.rightLim univ := by
    simpa only [Function.comp_def,neg_neg] using hL.comp_locallyBoundedVariationOn hnBV
  refine ⟨G.rightLim,hG.rightLim,hright,he,?_⟩
  simpa only [univ_inter] using hBV a b (mem_univ _) (mem_univ _)
end
end LSV
