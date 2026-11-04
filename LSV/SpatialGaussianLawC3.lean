import LSV.SpatialGaussianLawC2

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The six true C1 jets suffice to reconstruct C3 regularity. Mixed
partials are identified by the already established C2 Schwarz theorem. -/
theorem spatial_contDiff_three_of_jets (f : ℝ × ℝ → ℝ)
    (hj : ∀i : Fin 6, ContDiff ℝ 1 (spatialTestJet f i)) : ContDiff ℝ 3 f := by
  have h2 := spatial_contDiff_two_of_partials f
    ((hj 0).differentiable (by norm_num)) (hj 1) (hj 2)
  have hm : partialX (partialY f) = partialY (partialX f) := by
    funext z
    have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (h2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable (by norm_num) z
    have hx := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const ((0,1) : ℝ × ℝ) z)
    have hy := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const ((1,0) : ℝ × ℝ) z)
    change fderiv ℝ (fun x => fderiv ℝ f x (0,1)) z (1,0) =
      fderiv ℝ (fun x => fderiv ℝ f x (1,0)) z (0,1)
    rw [hx.fderiv, hy.fderiv]
    simpa using (h2.contDiffAt.isSymmSndFDerivAt (by norm_num)) (1,0) (0,1)
  have hx : ContDiff ℝ 2 (partialX f) := spatial_contDiff_two_of_partials _
    ((hj 1).differentiable (by norm_num)) (hj 3) (hj 4)
  have hy : ContDiff ℝ 2 (partialY f) := by
    apply spatial_contDiff_two_of_partials _ ((hj 2).differentiable (by norm_num))
    · change ContDiff ℝ 1 (partialX (partialY f))
      rw [hm]
      exact hj 4
    · exact hj 5
  apply (contDiff_succ_iff_fderiv_apply (n := (2 : ℕ∞ω))).mpr
  refine ⟨h2.differentiable (by norm_num), by simp, ?_⟩
  intro v
  have he : (fun z => fderiv ℝ f z v) =
      (fun z => v.1 * partialX f z + v.2 * partialY f z) := by
    funext z
    have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [he]
  exact (contDiff_const.mul hx).add (contDiff_const.mul hy)

theorem spatialGaussianLawWeight_contDiff_three (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) (f : ℝ × ℝ → ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ × ℝ))) :
    ContDiff ℝ 3 (spatialGaussianLawWeight μ A f) :=
  spatial_contDiff_three_of_jets _ (spatialGaussianLawWeight_jet_contDiff_one μ A hA f hfm hfi)

theorem spatialGaussianLawDensity_contDiff_three (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) : ContDiff ℝ 3 (spatialGaussianLawDensity μ A) :=
  spatialGaussianLawWeight_contDiff_three μ A hA (fun _ => 1) measurable_const (integrable_const 1)

/-- Qualitative C3 regularity of the actual quotient. A uniform bound on
third derivatives is a distinct quantitative statement. -/
theorem spatialGaussianConditionalWeight_contDiff_three (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) (f : ℝ × ℝ → ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ × ℝ))) :
    ContDiff ℝ 3 (spatialGaussianConditionalWeight μ A f) :=
  (spatialGaussianLawWeight_contDiff_three μ A hA f hfm hfi).div
    (spatialGaussianLawDensity_contDiff_three μ A hA)
    (fun z => (spatialGaussianLawDensity_positive μ A hA z).ne')

end
end LSV
