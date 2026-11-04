import LSV.ScalarResolventFeature
import LSV.ScalarResolventIdentification

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fubini lifts the explicit kernel factorisation to arbitrary probability
laws. Integrability on the threefold product follows from the already
computed kernel integral, not a moment assumption on the laws. -/
theorem scalarResolventFeaturePotential_gram (μ ν : ProbabilityMeasure ℝ) :
    Integrable (fun s => scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential ν s) ∧
      (∫ s, scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential ν s) =
        scalarResolventPairing μ ν := by
  let F := fun z : (ℝ × ℝ) × ℝ =>
    scalarResolventFeature z.1.1 z.2 * scalarResolventFeature z.1.2 z.2
  have hFm : Measurable F :=
    (scalarResolventFeature_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (scalarResolventFeature_measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have hpos (z : (ℝ × ℝ) × ℝ) : 0 ≤ F z :=
    mul_nonneg (scalarResolventFeature_bounds _ _).1 (scalarResolventFeature_bounds _ _).1
  have hinner (z : ℝ × ℝ) : (∫ s, ‖F (z,s)‖) = scalarResolventKernel (z.1-z.2) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
    exact scalarResolventKernel_feature_gram z.1 z.2
  have hFi : Integrable F ((μ.prod ν : Measure (ℝ × ℝ)).prod volume) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun z => scalarResolventFeature_product_integrable z.1 z.2), ?_⟩
    simp_rw [hinner]
    exact scalarResolventPairKernel.integrable (μ.prod ν : Measure (ℝ × ℝ))
  have houter (s : ℝ) : (∫ z, F (z,s) ∂(μ.prod ν : Measure (ℝ × ℝ))) =
      scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential ν s :=
    integral_prod_mul (fun x => scalarResolventFeature x s) (fun y => scalarResolventFeature y s)
  have hi := hFi.integral_prod_right
  simp_rw [houter] at hi
  refine ⟨hi, ?_⟩
  calc
    (∫ s, scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential ν s) =
        ∫ s, (∫ z, F (z,s) ∂(μ.prod ν : Measure (ℝ × ℝ))) := by simp_rw [houter]
    _ = ∫ z, (∫ s, F (z,s)) ∂(μ.prod ν : Measure (ℝ × ℝ)) :=
      (integral_integral_swap hFi).symm
    _ = scalarResolventPairing μ ν := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => scalarResolventKernel_feature_gram z.1 z.2)

/-- The averaged one-sided feature is in L2 for every probability law. -/
theorem scalarResolventFeaturePotential_memLp_two (μ : ProbabilityMeasure ℝ) :
    MemLp (scalarResolventFeaturePotential μ) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    (scalarResolventFeaturePotential_measurable μ).aestronglyMeasurable).mpr
  simpa only [pow_two] using (scalarResolventFeaturePotential_gram μ μ).1

/-- Exact square representation of the kernel energy. This proves its
positivity by a genuine Gram factorisation, not by pointwise positivity
of K (which would be insufficient for signed differences). -/
theorem scalarResolventEnergy_square (μ ν : ProbabilityMeasure ℝ) :
    Integrable (fun s => (scalarResolventFeaturePotential μ s - scalarResolventFeaturePotential ν s)^2) ∧
      scalarResolventEnergy μ ν =
        ∫ s, (scalarResolventFeaturePotential μ s - scalarResolventFeaturePotential ν s)^2 := by
  have hμμ := scalarResolventFeaturePotential_gram μ μ
  have hνν := scalarResolventFeaturePotential_gram ν ν
  have hμν := scalarResolventFeaturePotential_gram μ ν
  have hνμ := scalarResolventFeaturePotential_gram ν μ
  have he : (fun s => (scalarResolventFeaturePotential μ s - scalarResolventFeaturePotential ν s)^2) =
      (fun s => scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential μ s +
        scalarResolventFeaturePotential ν s * scalarResolventFeaturePotential ν s -
        scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential ν s -
        scalarResolventFeaturePotential ν s * scalarResolventFeaturePotential μ s) := by
    funext s
    ring
  rw [he]
  have hsum : Integrable (fun s =>
      scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential μ s +
      scalarResolventFeaturePotential ν s * scalarResolventFeaturePotential ν s) :=
    hμμ.1.add hνν.1
  have hsub : Integrable (fun s =>
      scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential μ s +
      scalarResolventFeaturePotential ν s * scalarResolventFeaturePotential ν s -
      scalarResolventFeaturePotential μ s * scalarResolventFeaturePotential ν s) :=
    hsum.sub hμν.1
  refine ⟨hsub.sub hνμ.1, ?_⟩
  rw [integral_sub hsub hνμ.1,
    integral_sub hsum hμν.1, integral_add hμμ.1 hνν.1,
    hμμ.2, hνν.2, hμν.2, hνμ.2]
  rfl

theorem scalarResolventEnergy_nonneg (μ ν : ProbabilityMeasure ℝ) :
    0 ≤ scalarResolventEnergy μ ν := by
  rw [(scalarResolventEnergy_square μ ν).2]
  exact integral_nonneg (fun s => sq_nonneg _)

theorem scalarResolventEnergy_zero_feature_eq_ae (μ ν : ProbabilityMeasure ℝ)
    (hzero : scalarResolventEnergy μ ν = 0) :
    scalarResolventFeaturePotential μ =ᵐ[volume] scalarResolventFeaturePotential ν := by
  obtain ⟨hi, he⟩ := scalarResolventEnergy_square μ ν
  have hz : (fun s => (scalarResolventFeaturePotential μ s - scalarResolventFeaturePotential ν s)^2)
      =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg _) hi).mp (he.symm.trans hzero)
  filter_upwards [hz] with s hs
  have hh : (scalarResolventFeaturePotential μ s - scalarResolventFeaturePotential ν s)^2 = 0 := hs
  nlinarith

end
end LSV
