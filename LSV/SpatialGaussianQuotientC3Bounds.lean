import LSV.SpatialGaussianLawC3
import LSV.SpatialQuotientJets

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- A bound on a scalar field and its genuine first Fréchet derivative
at one spatial point. Differentiability is part of the proved certificate. -/
structure SpatialC1BoundAt (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (B : ℝ) : Prop where
  differentiable : DifferentiableAt ℝ f z
  value_bound : ‖f z‖ ≤ B
  derivative_bound : ‖fderiv ℝ f z‖ ≤ B

namespace SpatialC1BoundAt

variable {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {B D : ℝ}

theorem nonnegative (h : SpatialC1BoundAt f z B) : 0 ≤ B :=
  (norm_nonneg _).trans h.value_bound

theorem mono (h : SpatialC1BoundAt f z B) (hBD : B ≤ D) :
    SpatialC1BoundAt f z D :=
  ⟨h.differentiable, h.value_bound.trans hBD, h.derivative_bound.trans hBD⟩

theorem sub (hf : SpatialC1BoundAt f z B) (hg : SpatialC1BoundAt g z D) :
    SpatialC1BoundAt (fun x => f x-g x) z (B+D) := by
  refine ⟨hf.differentiable.sub hg.differentiable,
    (norm_sub_le _ _).trans (add_le_add hf.value_bound hg.value_bound), ?_⟩
  change ‖fderiv ℝ (f-g) z‖ ≤ _
  rw [fderiv_sub hf.differentiable hg.differentiable]
  exact (norm_sub_le _ _).trans (add_le_add hf.derivative_bound hg.derivative_bound)

theorem mul (hf : SpatialC1BoundAt f z B) (hg : SpatialC1BoundAt g z D) :
    SpatialC1BoundAt (fun x => f x*g x) z (2*B*D) := by
  have hB := hf.nonnegative
  have hD := hg.nonnegative
  refine ⟨hf.differentiable.mul hg.differentiable, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hf.value_bound hg.value_bound (norm_nonneg _) hB).trans
      (by nlinarith [mul_nonneg hB hD])
  · calc
      _ ≤ ‖f z‖*‖fderiv ℝ g z‖+‖g z‖*‖fderiv ℝ f z‖ :=
        spatial_fderiv_mul_norm_le f g z hf.differentiable hg.differentiable
      _ ≤ B*D+D*B := by
        exact add_le_add
          (mul_le_mul hf.value_bound hg.derivative_bound (norm_nonneg _) hB)
          (mul_le_mul hg.value_bound hf.derivative_bound (norm_nonneg _) hD)
      _ = _ := by ring

theorem div (hf : SpatialC1BoundAt f z B) (hg : SpatialC1BoundAt g z D)
    (c : ℝ) (hc : 0 < c) (hgc : c ≤ g z) :
    SpatialC1BoundAt (fun x => f x/g x) z (B*D/c^2+B/c) := by
  have hB := hf.nonnegative
  have hD := hg.nonnegative
  have hgp : 0 < g z := hc.trans_le hgc
  have hdiff : DifferentiableAt ℝ (fun x => f x/g x) z := by
    have he : (fun x => f x/g x) = f*g⁻¹ := by funext x; exact div_eq_mul_inv _ _
    rw [he]
    exact hf.differentiable.mul (hg.differentiable.inv hgp.ne')
  refine ⟨hdiff, ?_, ?_⟩
  · rw [norm_div, Real.norm_of_nonneg hgp.le]
    have hv := (div_le_div_of_nonneg_right hf.value_bound hgp.le).trans
      (div_le_div_of_nonneg_left hB hc hgc)
    exact hv.trans (le_add_of_nonneg_left (by positivity))
  · exact (spatial_quotient_fderiv_bound f g z hf.differentiable hg.differentiable
      c B B D hc hgc hf.value_bound hf.derivative_bound hg.derivative_bound).trans_eq
        (by ring)

end SpatialC1BoundAt

/-- Differentiating the rational second-jet formulas yields real third
derivative bounds. Every estimate is linear in the numerator budget M. -/
theorem spatialQuotientJet_C1_bound (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃U : ℝ, 0 ≤ U ∧ ∀(N D : Fin 6 → ℝ × ℝ → ℝ) (z : ℝ × ℝ)
      (M : ℝ), 0 ≤ M → c ≤ D 0 z →
      (∀i, SpatialC1BoundAt (N i) z (B*M)) →
      (∀i, SpatialC1BoundAt (D i) z B) →
      ∀i : Fin 6, SpatialC1BoundAt
        (fun y => spatialQuotientJet (fun j => N j y) (fun j => D j y) i) z (U*M) := by
  let U0 := B^2/c^2+B/c
  let U1 := 8*B^4/c^4+4*B^2/c^2
  let V := B+4*U1*B+2*U0*B
  let U2 := V*B/c^2+V/c
  have hu0 : 0 ≤ U0 := by dsimp [U0]; positivity
  have hu1 : 0 ≤ U1 := by dsimp [U1]; positivity
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have hu2 : 0 ≤ U2 := by dsimp [U2]; positivity
  refine ⟨U0+U1+U2, by positivity, ?_⟩
  intro N D z M hM hDz hN hD
  have h0 : SpatialC1BoundAt (fun y => N 0 y/D 0 y) z (U0*M) := by
    convert (hN 0).div (hD 0) c hc hDz using 1 <;> dsimp [U0] <;> ring
  have hfirst (j : Fin 6) : SpatialC1BoundAt
      (fun y => scalarQuotientFirstJet (N 0 y) (N j y) (D 0 y) (D j y)) z (U1*M) := by
    have hnum := ((hN j).mul (hD 0)).sub ((hN 0).mul (hD j))
    have hden := (hD 0).mul (hD 0)
    have hlow : c^2 ≤ D 0 z*D 0 z := by nlinarith
    have hh := hnum.div hden (c^2) (sq_pos_of_pos hc) hlow
    convert hh using 1 <;> dsimp [scalarQuotientFirstJet, U1] <;> ring
  have hsecond (j k l : Fin 6) : SpatialC1BoundAt
      (fun y => scalarQuotientSecondJet (N 0 y) (N j y) (N k y) (N l y)
        (D 0 y) (D j y) (D k y) (D l y)) z (U2*M) := by
    have hnum := (((hN l).sub ((hfirst j).mul (hD k))).sub
      ((hfirst k).mul (hD j))).sub (h0.mul (hD l))
    have hh := hnum.div (hD 0) c hc hDz
    convert hh using 1 <;> dsimp [scalarQuotientSecondJet, U2, V] <;> ring
  have h0' := h0.mono (mul_le_mul_of_nonneg_right (by linarith : U0 ≤ U0+U1+U2) hM)
  have hfirst' (j : Fin 6) := (hfirst j).mono
    (mul_le_mul_of_nonneg_right (by linarith : U1 ≤ U0+U1+U2) hM)
  have hsecond' (j k l : Fin 6) := (hsecond j k l).mono
    (mul_le_mul_of_nonneg_right (by linarith : U2 ≤ U0+U1+U2) hM)
  intro i
  fin_cases i
  · exact h0'
  · exact hfirst' 1
  · exact hfirst' 2
  · exact hsecond' 1 1 3
  · exact hsecond' 1 2 4
  · exact hsecond' 2 2 5

/-- Uniform C1 budgets for all six true jets of the Gaussian conditional
average. The derivatives of the xx, xy and yy jets are actual order-three
derivatives, and the weight enters only through its original L1 norm. -/
theorem spatialGaussianConditionalWeight_uniform_C3_bound
    (lo hi : ℝ) (hlo : 0 < lo) (c : ℝ) (hc : 0 < c) :
    ∃B : ℝ, 0 ≤ B ∧ ∀(μ : ProbabilityMeasure (ℝ × ℝ)) (A : ℝ), A ∈ Icc lo hi →
      ∀f : ℝ × ℝ → ℝ, Measurable f → Integrable f (μ : Measure (ℝ × ℝ)) →
      ∀z, c ≤ spatialGaussianLawDensity μ A z → ∀i : Fin 6,
        ‖spatialTestJet (spatialGaussianConditionalWeight μ A f) i z‖ ≤
          B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (spatialTestJet (spatialGaussianConditionalWeight μ A f) i) z‖ ≤
          B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) := by
  obtain ⟨B, hB, hb⟩ := spatialGaussianLawWeight_jet_uniform_C1_bound lo hi hlo
  obtain ⟨U, hU, hu⟩ := spatialQuotientJet_C1_bound c B hc hB
  refine ⟨U, hU, ?_⟩
  intro μ A hA f hfm hfi z hz i
  have hAp := hlo.trans_le hA.1
  let N := spatialGaussianLawWeight μ A f
  let D := spatialGaussianLawDensity μ A
  have hNj := hb μ A hA f hfm hfi
  have hDj := hb μ A hA (fun _ => 1) measurable_const (integrable_const 1)
  simp only [norm_one, integral_const, probReal_univ, one_smul, mul_one] at hDj
  have hNreg := spatialGaussianLawWeight_jet_contDiff_one μ A hAp f hfm hfi
  have hDreg := spatialGaussianLawWeight_jet_contDiff_one μ A hAp
    (fun _ => 1) measurable_const (integrable_const 1)
  have hh := hu (fun j => spatialTestJet N j) (fun j => spatialTestJet D j) z
    (∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) (integral_nonneg (fun _ => norm_nonneg _)) hz
    (fun j => ⟨(hNreg j).differentiable (by norm_num) z, (hNj j z).1, (hNj j z).2⟩)
    (fun j => ⟨(hDreg j).differentiable (by norm_num) z, (hDj j z).1, (hDj j z).2⟩) i
  have he : spatialTestJet (spatialGaussianConditionalWeight μ A f) i =
      (fun y => spatialQuotientJet (fun j => spatialTestJet N j y)
        (fun j => spatialTestJet D j y) i) := by
    funext y
    exact spatialTestJet_quotient N D
      (spatialGaussianLawWeight_contDiff_two μ A hAp f hfm hfi)
      (spatialGaussianLawDensity_contDiff_two μ A hAp)
      (fun y => (spatialGaussianLawDensity_positive μ A hAp y).ne') i y
  rw [he]
  exact ⟨hh.value_bound, hh.derivative_bound⟩

/-- C3 regularity gives C1 regularity of each of the six actual jets. -/
theorem spatialTestJet_contDiff_one_of_contDiff_three (f : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) (i : Fin 6) : ContDiff ℝ 1 (spatialTestJet f i) := by
  have hx : ContDiff ℝ 2 (partialX f) :=
    (hf.fderiv_right (m := (2 : ℕ∞ω)) (by norm_num)).clm_apply contDiff_const
  have hy : ContDiff ℝ 2 (partialY f) :=
    (hf.fderiv_right (m := (2 : ℕ∞ω)) (by norm_num)).clm_apply contDiff_const
  fin_cases i
  · exact hf.of_le (by norm_num)
  · exact hx.of_le (by norm_num)
  · exact hy.of_le (by norm_num)
  · exact spatialDirectionalPartial_contDiff_one (1,0) (partialX f) hx
  · exact spatialDirectionalPartial_contDiff_one (0,1) (partialX f) hx
  · exact spatialDirectionalPartial_contDiff_one (0,1) (partialY f) hy

end
end LSV
