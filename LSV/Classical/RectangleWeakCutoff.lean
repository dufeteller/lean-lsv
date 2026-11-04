import LSV.Classical.WeakTorusSpatialTestFibres
import LSV.Classical.WeakGlobalTranslations

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An interior supported multiplier converts rectangle integrability into
whole-space integrability. No derivative of a zero extension is taken. -/
theorem rectangle_supported_mul_integrable (Lx Ly : ℝ) (p F : ℝ×ℝ→ℝ)
    (hp : Integrable p (rectangleMeasure Lx Ly)) (hF : Continuous F)
    (hcF : HasCompactSupport F)
    (hsF : tsupport F⊆Icc 0 Lx ×ˢ Icc 0 Ly) :
    Integrable (fun z=>p z*F z) volume := by
  obtain ⟨B,hB⟩:=hF.bounded_above_of_compact_support hcF
  have hi:=hp.mul_bdd hF.aestronglyMeasurable (ae_of_all _ hB)
  have hb : rectangleMeasure Lx Ly=(volume : Measure (ℝ×ℝ)).restrict (Icc 0 Lx ×ˢ Icc 0 Ly):=
    Measure.prod_restrict _ _
  rw [hb] at hi
  have hh:=(integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hi
  have he : (Icc 0 Lx ×ˢ Icc 0 Ly).indicator (fun z=>p z*F z)=fun z=>p z*F z := by
    funext z
    by_cases hz : z∈Icc 0 Lx ×ˢ Icc 0 Ly
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport (fun h=>hz (hsF h)),mul_zero]
  rwa [he] at hh

theorem rectangle_integral_eq_global_of_supported_right (Lx Ly : ℝ) (p F : ℝ×ℝ→ℝ)
    (hsF : tsupport F⊆Icc 0 Lx ×ˢ Icc 0 Ly) :
    (∫ z,p z*F z ∂rectangleMeasure Lx Ly)=∫ z,p z*F z ∂volume := by
  have hb : rectangleMeasure Lx Ly=(volume : Measure (ℝ×ℝ)).restrict (Icc 0 Lx ×ˢ Icc 0 Ly):=
    Measure.prod_restrict _ _
  rw [hb]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hsF h)),mul_zero]

/-- The true weak product rule with an interior cutoff. It yields an L1
weak derivative on the whole space from the original rectangle identity. -/
theorem rectangle_weak_cutoff_derivative (Lx Ly : ℝ) (p D : ℝ×ℝ→ℝ)
    (hp : Integrable p (rectangleMeasure Lx Ly)) (hD : Integrable D (rectangleMeasure Lx Ly))
    (v : ℝ×ℝ)
    (hw : ∀ ψ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→tsupport ψ⊆Ioo 0 Lx ×ˢ Ioo 0 Ly→
      (∫ z,D z*ψ z ∂rectangleMeasure Lx Ly)=
        -(∫ z,p z*fderiv ℝ ψ z v ∂rectangleMeasure Lx Ly))
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ⊆Ioo 0 Lx ×ˢ Ioo 0 Ly) :
    Integrable (fun z=>χ z*p z) volume ∧
    Integrable (fun z=>χ z*D z+p z*fderiv ℝ χ z v) volume ∧
    ∀ φ : smoothCompactTests,
      (∫ z,(χ z*D z+p z*fderiv ℝ χ z v)*φ z ∂volume)=
        -(∫ z,χ z*p z*smoothTestDerivative v φ z ∂volume) := by
  have hcClosed : tsupport χ⊆Icc 0 Lx ×ˢ Icc 0 Ly:=
    hsχ.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hsDχ : tsupport (fun z=>fderiv ℝ χ z v)⊆Icc 0 Lx ×ˢ Icc 0 Ly:=
    (tsupport_fderiv_apply_subset ℝ v).trans hcClosed
  have hDχs : ContDiff ℝ ∞ (fun z=>fderiv ℝ χ z v):=
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hiχp : Integrable (fun z=>χ z*p z) volume:=
    (rectangle_supported_mul_integrable Lx Ly p χ hp hχ.continuous hcχ hcClosed).congr
      (ae_of_all _ (fun z=>mul_comm _ _))
  have hiχD : Integrable (fun z=>χ z*D z) volume:=
    (rectangle_supported_mul_integrable Lx Ly D χ hD hχ.continuous hcχ hcClosed).congr
      (ae_of_all _ (fun z=>mul_comm _ _))
  have hipDχ:=rectangle_supported_mul_integrable Lx Ly p (fun z=>fderiv ℝ χ z v) hp
    hDχs.continuous (hcχ.fderiv_apply ℝ v) hsDχ
  refine ⟨hiχp,hiχD.add hipDχ,?_⟩
  intro φ
  let ψ : ℝ×ℝ→ℝ:=fun z=>χ z*φ z
  have hψ : ContDiff ℝ ∞ ψ:=hχ.mul φ.property.1
  have hsψ : tsupport ψ⊆tsupport χ:=tsupport_mul_subset_left
  have he:=hw ψ hψ (hsψ.trans hsχ)
  rw [rectangle_integral_eq_global_of_supported_right Lx Ly D ψ (hsψ.trans hcClosed),
    rectangle_integral_eq_global_of_supported_right Lx Ly p (fun z=>fderiv ℝ ψ z v)
      ((tsupport_fderiv_apply_subset ℝ v).trans (hsψ.trans hcClosed))] at he
  obtain ⟨B,hB⟩:=φ.property.1.continuous.bounded_above_of_compact_support φ.property.2
  have hdφs : ContDiff ℝ ∞ (fun z=>fderiv ℝ (φ : ℝ×ℝ→ℝ) z v):=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨C,hC⟩:=hdφs.continuous.bounded_above_of_compact_support (φ.property.2.fderiv_apply ℝ v)
  have hiA : Integrable (fun z=>χ z*D z*φ z) volume:=
    hiχD.mul_bdd φ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have hiB : Integrable (fun z=>p z*fderiv ℝ χ z v*φ z) volume:=
    hipDχ.mul_bdd φ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have hiC : Integrable (fun z=>χ z*p z*smoothTestDerivative v φ z) volume:=
    hiχp.mul_bdd hdφs.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hder (z : ℝ×ℝ) : fderiv ℝ ψ z v=fderiv ℝ χ z v*φ z+χ z*smoothTestDerivative v φ z := by
    have h1:=(hχ.differentiable (by simp) z).hasFDerivAt
    have h2:=(φ.property.1.differentiable (by simp) z).hasFDerivAt
    have hh:=congrArg (fun A : (ℝ×ℝ)→L[ℝ]ℝ=>A v) (h1.mul h2).fderiv
    change fderiv ℝ (χ*(φ : ℝ×ℝ→ℝ)) z v=
      fderiv ℝ χ z v*φ z+χ z*fderiv ℝ (φ : ℝ×ℝ→ℝ) z v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at hh
    rw [hh]
    ring
  have hleft : (∫ z,D z*ψ z ∂volume)=∫ z,χ z*D z*φ z ∂volume:=by
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by dsimp only [ψ]; ring)
  have hright : (∫ z,p z*fderiv ℝ ψ z v ∂volume)=
      (∫ z,p z*fderiv ℝ χ z v*φ z ∂volume)+(∫ z,χ z*p z*smoothTestDerivative v φ z ∂volume) := by
    rw [←integral_add hiB hiC]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by simp only [hder,Pi.add_apply]; ring)
  rw [hleft,hright] at he
  have hgoal : (∫ z,(χ z*D z+p z*fderiv ℝ χ z v)*φ z ∂volume)=
      (∫ z,χ z*D z*φ z ∂volume)+(∫ z,p z*fderiv ℝ χ z v*φ z ∂volume) := by
    rw [←integral_add hiA hiB]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by simp only [Pi.add_apply]; ring)
  rw [hgoal]
  linarith

end
end LSV
