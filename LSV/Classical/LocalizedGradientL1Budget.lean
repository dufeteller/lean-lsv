import LSV.Classical.CenteredCutoffL1Budget
import LSV.Classical.ActualCenteredCutoffDerivative
import LSV.Classical.ActualTimewiseLawTransfer

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The weak product rule after centring has a quantitative L1 budget. -/
theorem centered_cutoff_gradient_spaceTime_L1 (μ : Measure ℝ) [SFinite μ]
    (Lx Ly : ℝ) (p D : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p (μ.prod (rectangleMeasure Lx Ly)))
    (hD : Integrable D (μ.prod (rectangleMeasure Lx Ly)))
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (v : ℝ×ℝ) (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hbχ : ∀ z,|χ z|≤B) (hdχ : ∀ z,|fderiv ℝ χ z v|≤C)
    (hsχ : ∀ z∈tsupport χ,z+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly) :
    let G:=fun w : ℝ×(ℝ×ℝ)=>χ w.2*D (w.1,w.2+(Lx/2,Ly/2))+
      p (w.1,w.2+(Lx/2,Ly/2))*fderiv ℝ χ w.2 v
    Integrable G (μ.prod volume) ∧
    (∫ w,|G w| ∂μ.prod volume)≤B*(∫ w,|D w| ∂μ.prod (rectangleMeasure Lx Ly))+
      C*(∫ w,|p w| ∂μ.prod (rectangleMeasure Lx Ly)) := by
  intro G
  have h1:=centered_cutoff_spaceTime_L1 μ Lx Ly D hD χ hχ.continuous.measurable B hB hbχ
    (fun z hz=>hsχ z (subset_tsupport χ hz))
  have hdiff : ContDiff ℝ ∞ (fun z=>fderiv ℝ χ z v):=
    (show ContDiff ℝ ∞ (fderiv ℝ χ) from hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have h2:=centered_cutoff_spaceTime_L1 μ Lx Ly p hp (fun z=>fderiv ℝ χ z v)
    hdiff.continuous.measurable C hC hdχ (fun z hz=>hsχ z
      ((tsupport_fderiv_apply_subset ℝ v) (subset_tsupport _ hz)))
  have he : G=(fun w : ℝ×(ℝ×ℝ)=>χ w.2*D (w.1,w.2+(Lx/2,Ly/2)))+
      (fun w : ℝ×(ℝ×ℝ)=>fderiv ℝ χ w.2 v*p (w.1,w.2+(Lx/2,Ly/2))) := by
    funext w; dsimp [G]; ring
  have hi : Integrable G (μ.prod volume):=by rw [he];exact h1.1.add h2.1
  refine ⟨hi,?_⟩
  have hh:=integral_mono hi.abs (h1.1.abs.add h2.1.abs) (fun w=>by
    rw [he];exact abs_add_le _ _)
  simp only [Pi.add_apply] at hh
  rw [integral_add h1.1.abs h2.1.abs] at hh
  exact hh.trans (add_le_add h1.2 h2.2)

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The uncentred density also has its exact mass on any time slab. -/
theorem actual_density_time_slab_L1 (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤g.T) :
    (∫ w,|L.density w| ∂(volume.restrict (Icc s t)).prod
      (rectangleMeasure g.initial.Lx g.initial.Ly))=t-s := by
  let ν:=rectangleMeasure g.initial.Lx g.initial.Ly
  have hle : (volume.restrict (Icc s t)).prod ν≤(volume : Measure ℝ).prod ν:=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hi:=(L1.integrable_coeFn L.density).mono_measure hle
  have hn:=L.nonnegative.filter_mono (ae_mono hle)
  have he : (fun w=>|L.density w|)=ᵐ[(volume.restrict (Icc s t)).prod ν]
      (fun w=>L.density w):=hn.mono (fun _ hw=>abs_of_nonneg hw)
  rw [integral_congr_ae he,integral_prod _ hi]
  have hsub : Icc s t⊆Icc 0 g.T:=fun u hu=>⟨hs.trans hu.1,hu.2.trans ht⟩
  have hm:=(S.actual_density_mass_timewise hg L).filter_mono
    (ae_mono (Measure.restrict_mono_set (μ:=volume) hsub))
  rw [integral_congr_ae hm]
  simp [Measure.real,Real.volume_Icc,sub_nonneg.mpr hst]

end ClassicalSelectedFiniteDensitySequence
end
end LSV
