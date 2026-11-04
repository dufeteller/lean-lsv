import LSV.SpatialGaussianLawC2
import LSV.SpatialGaussianQuotientBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

theorem spatial_fderiv_mul_norm_le (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ‖fderiv ℝ (fun x => f x * g x) z‖ ≤
      ‖f z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ f z‖ := by
  change ‖fderiv ℝ (f*g) z‖ ≤ _
  rw [fderiv_mul hf hg]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])

/-- A first directional derivative of the quotient, as an equality of
the actual derivative fields on the whole plane. -/
theorem spatial_directional_quotient_eq (f g : ℝ × ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hgn : ∀z, g z ≠ 0)
    (u : ℝ × ℝ) :
    (fun z => fderiv ℝ (fun x => f x / g x) z u) =
      (fun z => (fderiv ℝ f z u * g z - f z * fderiv ℝ g z u) / (g z * g z)) := by
  funext z
  have hinv := (hasDerivAt_inv (hgn z)).comp_hasFDerivAt z (hg z).hasFDerivAt
  have hh := (hf z).hasFDerivAt.mul hinv
  change fderiv ℝ (f * ((fun y : ℝ => y⁻¹) ∘ g)) z u = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  <;> ring

/-- The derivative of a directional derivative of a quotient is bounded
using only real derivatives of the numerator and denominator. The bound
is linear in the numerator budget M, with no square of that budget. -/
theorem spatial_quotient_directional_fderiv_bound (f g : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hgn : ∀z, g z ≠ 0)
    (z u : ℝ × ℝ) (c B M : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hgc : c ≤ g z)
    (hf0 : ‖f z‖ ≤ B*M) (hg0 : ‖g z‖ ≤ B)
    (hf1 : ‖fderiv ℝ f z‖ ≤ B*M) (hg1 : ‖fderiv ℝ g z‖ ≤ B)
    (hfu0 : ‖fderiv ℝ f z u‖ ≤ B*M) (hgu0 : ‖fderiv ℝ g z u‖ ≤ B)
    (hfu1 : ‖fderiv ℝ (fun x => fderiv ℝ f x u) z‖ ≤ B*M)
    (hgu1 : ‖fderiv ℝ (fun x => fderiv ℝ g x u) z‖ ≤ B) :
    ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y / g y) x u) z‖ ≤
      (4*B^4/c^4 + 4*B^2/c^2)*M := by
  let fu := fun x => fderiv ℝ f x u
  let gu := fun x => fderiv ℝ g x u
  let N := fun x => fu x*g x - f x*gu x
  let D := fun x => g x*g x
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  have hfud : Differentiable ℝ fu :=
    ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hgud : Differentiable ℝ gu :=
    ((hg.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hNd : DifferentiableAt ℝ N z :=
    ((hfud z).mul (hgd z)).sub ((hfd z).mul (hgud z))
  have hDd : DifferentiableAt ℝ D z := (hgd z).mul (hgd z)
  have hN0 : ‖N z‖ ≤ 2*B^2*M := by
    calc
      _ ≤ ‖fu z*g z‖ + ‖f z*gu z‖ := norm_sub_le _ _
      _ = ‖fu z‖*‖g z‖ + ‖f z‖*‖gu z‖ := by rw [norm_mul, norm_mul]
      _ ≤ (B*M)*B + (B*M)*B := by gcongr
      _ = _ := by ring
  have hN1 : ‖fderiv ℝ N z‖ ≤ 4*B^2*M := by
    change ‖fderiv ℝ (fu*g-f*gu) z‖ ≤ _
    rw [fderiv_sub ((hfud z).mul (hgd z)) ((hfd z).mul (hgud z))]
    calc
      _ ≤ ‖fderiv ℝ (fun x => fu x*g x) z‖ + ‖fderiv ℝ (fun x => f x*gu x) z‖ := norm_sub_le _ _
      _ ≤ (‖fu z‖*‖fderiv ℝ g z‖ + ‖g z‖*‖fderiv ℝ fu z‖) +
          (‖f z‖*‖fderiv ℝ gu z‖ + ‖gu z‖*‖fderiv ℝ f z‖) :=
        add_le_add (spatial_fderiv_mul_norm_le fu g z (hfud z) (hgd z))
          (spatial_fderiv_mul_norm_le f gu z (hfd z) (hgud z))
      _ ≤ ((B*M)*B + B*(B*M)) + ((B*M)*B + B*(B*M)) := by gcongr
      _ = _ := by ring
  have hD1 : ‖fderiv ℝ D z‖ ≤ 2*B^2 := by
    calc
      _ ≤ ‖g z‖*‖fderiv ℝ g z‖ + ‖g z‖*‖fderiv ℝ g z‖ :=
        spatial_fderiv_mul_norm_le g g z (hgd z) (hgd z)
      _ ≤ B*B + B*B := by gcongr
      _ = _ := by ring
  rw [spatial_directional_quotient_eq f g hfd hgd hgn u]
  have hD0 : c^2 ≤ D z := by dsimp [D]; nlinarith
  have hh := spatial_quotient_fderiv_bound N D z hNd hDd (c^2)
    (2*B^2*M) (4*B^2*M) (2*B^2) (sq_pos_of_pos hc) hD0 hN0 hN1 hD1
  exact hh.trans_eq (by simp only [div_eq_mul_inv, inv_pow]; ring)

/-- Uniform local C2 budgets for the actual Gaussian conditional average.
Both Hessian rows are controlled, and the original weight appears only
through its L1 norm. The lower density bound is supplied by compactness. -/
theorem spatialGaussianConditionalWeight_uniform_C2_bound
    (lo hi : ℝ) (hlo : 0 < lo) (c : ℝ) (hc : 0 < c) :
    ∃B : ℝ, 0 ≤ B ∧ ∀(μ : ProbabilityMeasure (ℝ × ℝ)) (A : ℝ), A ∈ Icc lo hi →
      ∀f : ℝ × ℝ → ℝ, Measurable f → Integrable f (μ : Measure (ℝ × ℝ)) →
      ∀z, c ≤ spatialGaussianLawDensity μ A z →
        ‖spatialGaussianConditionalWeight μ A f z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (spatialGaussianConditionalWeight μ A f) z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (partialX (spatialGaussianConditionalWeight μ A f)) z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (partialY (spatialGaussianConditionalWeight μ A f)) z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) := by
  obtain ⟨B, hB, hb⟩ := spatialGaussianLawWeight_jet_uniform_C1_bound lo hi hlo
  let U0 := B/c
  let U1 := B^2/c^2+B/c
  let U2 := 4*B^4/c^4+4*B^2/c^2
  have hu0 : 0 ≤ U0 := by dsimp [U0]; positivity
  have hu1 : 0 ≤ U1 := by dsimp [U1]; positivity
  have hu2 : 0 ≤ U2 := by dsimp [U2]; positivity
  refine ⟨U0+U1+U2, by positivity, ?_⟩
  intro μ A hA f hfm hfi z hz
  have hAp := hlo.trans_le hA.1
  let M := ∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hN := hb μ A hA f hfm hfi
  have hD := hb μ A hA (fun _ => 1) measurable_const (integrable_const 1)
  simp only [norm_one, integral_const, probReal_univ, one_smul, mul_one] at hD
  have hnf := spatialGaussianLawWeight_contDiff_two μ A hAp f hfm hfi
  have hdf := spatialGaussianLawDensity_contDiff_two μ A hAp
  have hdn := fun y => (spatialGaussianLawDensity_positive μ A hAp y).ne'
  have h0 : ‖spatialGaussianConditionalWeight μ A f z‖ ≤ U0*M := by
    change ‖spatialGaussianLawWeight μ A f z / spatialGaussianLawDensity μ A z‖ ≤ _
    rw [norm_div, Real.norm_of_nonneg (spatialGaussianLawDensity_positive μ A hAp z).le]
    calc
      _ ≤ (B*M)/c := (div_le_div_of_nonneg_right (hN 0 z).1
        (spatialGaussianLawDensity_positive μ A hAp z).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hB hM) hc hz)
      _ = _ := by dsimp [U0]; ring
  have h1 : ‖fderiv ℝ (spatialGaussianConditionalWeight μ A f) z‖ ≤ U1*M := by
    have hh := spatial_quotient_fderiv_bound
      (spatialGaussianLawWeight μ A f) (spatialGaussianLawDensity μ A) z
      (hnf.differentiable (by norm_num) z) (hdf.differentiable (by norm_num) z)
      c (B*M) (B*M) B hc hz (hN 0 z).1 (hN 0 z).2 (hD 0 z).2
    exact hh.trans_eq (by dsimp [U1]; ring)
  have h2 : ‖fderiv ℝ (partialX (spatialGaussianConditionalWeight μ A f)) z‖ ≤ U2*M :=
    spatial_quotient_directional_fderiv_bound _ _ hnf hdf hdn z (1,0) c B M hc hB hM hz
      (hN 0 z).1 (hD 0 z).1 (hN 0 z).2 (hD 0 z).2
      (hN 1 z).1 (hD 1 z).1 (hN 1 z).2 (hD 1 z).2
  have h3 : ‖fderiv ℝ (partialY (spatialGaussianConditionalWeight μ A f)) z‖ ≤ U2*M :=
    spatial_quotient_directional_fderiv_bound _ _ hnf hdf hdn z (0,1) c B M hc hB hM hz
      (hN 0 z).1 (hD 0 z).1 (hN 0 z).2 (hD 0 z).2
      (hN 2 z).1 (hD 2 z).1 (hN 2 z).2 (hD 2 z).2
  exact ⟨h0.trans (mul_le_mul_of_nonneg_right (by linarith) hM),
    h1.trans (mul_le_mul_of_nonneg_right (by linarith) hM),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hM),
    h3.trans (mul_le_mul_of_nonneg_right (by linarith) hM)⟩

end
end LSV
