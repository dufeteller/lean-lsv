import LSV.SpaceTimeL2Translations
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Pairings of independently translated L2 fields are jointly continuous,
even after restricting the time integral to an arbitrary fixed measurable
window. No pointwise continuity or uniform boundedness of the fields is
required. -/
theorem spaceTime_L2_shifted_pairing_continuous
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.prod volume))
    (hg : MemLp g 2 (volume.prod volume)) (S : Set ℝ) :
    Continuous (fun h : ℝ × ℝ => ∫ s in S,∫ x,f (s+h.1,x)*g (s+h.2,x)) := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let ν : Measure (ℝ × ℝ) := (volume.restrict S).prod volume
  have hle : ν≤(1:ℝ≥0∞) • μ := by
    simpa only [one_smul] using Measure.prod_mono (Measure.restrict_le_self (μ:=volume) (s:=S))
      (le_rfl : (volume : Measure ℝ)≤volume)
  let R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν := Lp.LpToLpOfMeasureLeSMul (by norm_num) hle
  let F := hf.toLp f
  let G := hg.toLp g
  let shift := fun (H : Lp ℝ 2 μ) (h : ℝ) =>
    Lp.compMeasurePreserving (realTimeTranslation h) (realTimeTranslation_measurePreserving h) H
  have hF : Continuous (fun h : ℝ × ℝ => R (shift F h.1)) :=
    R.continuous.comp ((spaceTime_L2_translation_continuous F).comp continuous_fst)
  have hG : Continuous (fun h : ℝ × ℝ => R (shift G h.2)) :=
    R.continuous.comp ((spaceTime_L2_translation_continuous G).comp continuous_snd)
  have hrep (k : ℝ × ℝ → ℝ) (hk : MemLp k 2 μ) (h : ℝ) :
      (R (shift (hk.toLp k) h) : ℝ × ℝ → ℝ) =ᵐ[ν] (fun z => k (z.1+h,z.2)) := by
    have hred := Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num : (1:ℝ≥0∞)≠⊤) hle
      (shift (hk.toLp k) h)
    have hshift := Lp.coeFn_compMeasurePreserving (hk.toLp k) (realTimeTranslation_measurePreserving h)
    have hval := (realTimeTranslation_measurePreserving h).quasiMeasurePreserving.ae hk.coeFn_toLp
    have hνμ : ν≤μ := by simpa only [one_smul] using hle
    filter_upwards [hred,hshift.filter_mono (ae_mono hνμ),hval.filter_mono (ae_mono hνμ)]
      with z hr hs hv
    change (R (shift (hk.toLp k) h)) z=(shift (hk.toLp k) h) z at hr
    change (shift (hk.toLp k) h) z=(hk.toLp k) (z.1+h,z.2) at hs
    change (hk.toLp k) (z.1+h,z.2)=k (z.1+h,z.2) at hv
    exact hr.trans (hs.trans hv)
  have he (h : ℝ × ℝ) : inner ℝ (R (shift F h.1)) (R (shift G h.2))=
      ∫ s in S,∫ x,f (s+h.1,x)*g (s+h.2,x) := by
    have hi : Integrable (fun z : ℝ × ℝ => f (z.1+h.1,z.2)*g (z.1+h.2,z.2)) ν :=
      ((Lp.memLp (R (shift F h.1))).integrable_mul (Lp.memLp (R (shift G h.2)))).congr
        ((hrep f hf h.1).mul (hrep g hg h.2))
    rw [L2.inner_def,← integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [hrep f hf h.1,hrep g hg h.2] with z hz hw
    rw [hz,hw]
    simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  exact (hF.inner hG).congr he

end
end LSV
