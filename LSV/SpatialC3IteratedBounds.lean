import LSV.SpatialGaussianQuotientC3Bounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxRecDepth 2000
namespace LSV
noncomputable section

theorem planar_linear_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (ℝ × ℝ) →L[ℝ] F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ‖L (1,0)‖ ≤ B) (hy : ‖L (0,1)‖ ≤ B) : ‖L‖ ≤ 2*B := by
  apply ContinuousLinearMap.opNorm_le_bound L (by positivity)
  intro v
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  calc
    ‖L v‖ = ‖v.1 • L (1,0) + v.2 • L (0,1)‖ := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    _ ≤ ‖v.1‖*‖L (1,0)‖ + ‖v.2‖*‖L (0,1)‖ := by
      simpa only [norm_smul] using norm_add_le (v.1 • L (1,0)) (v.2 • L (0,1))
    _ ≤ ‖v‖*B + ‖v‖*B := add_le_add
      (mul_le_mul (norm_fst_le v) hx (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le v) hy (norm_nonneg _) (norm_nonneg _))
    _ = (2*B)*‖v‖ := by ring

/-- Bounds on the two evaluated derivative maps control the whole
derivative of an operator-valued map. This is an operator-norm estimate,
not just a bound on its coordinate values. -/
theorem planar_fderiv_clm_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → (ℝ × ℝ) →L[ℝ] F) (x : E) (hg : DifferentiableAt ℝ g x)
    (B : ℝ) (hB : 0 ≤ B)
    (hx : ‖fderiv ℝ (fun y => g y (1,0)) x‖ ≤ B)
    (hy : ‖fderiv ℝ (fun y => g y (0,1)) x‖ ≤ B) :
    ‖fderiv ℝ g x‖ ≤ 2*B := by
  have he (v : ℝ × ℝ) : (fderiv ℝ g x).flip v =
      fderiv ℝ (fun y => g y v) x := by
    have hd := hg.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using hd.fderiv.symm
  rw [← ContinuousLinearMap.opNorm_flip (fderiv ℝ g x)]
  exact planar_linear_norm_le _ B hB (by simpa only [he] using hx) (by simpa only [he] using hy)

theorem spatial_norm_iteratedFDeriv_two (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n:=1), norm_iteratedFDeriv_one]

/-- The six C1 jets control the genuine iterated derivatives through
order three. The third derivative bound uses Hessian symmetry, which
follows from the stated C3 regularity. -/
theorem spatial_iteratedFDeriv_le_of_jet_C1 (f : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) (x : ℝ × ℝ) (B : ℝ)
    (hb : ∀i : Fin 6, SpatialC1BoundAt (spatialTestJet f i) x B)
    (n : ℕ) (hn : n ≤ 3) : ‖iteratedFDeriv ℝ n f x‖ ≤ 4*B := by
  have hB : 0 ≤ B := (hb 0).nonnegative
  have hdf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd2f : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hdf.fderiv_right (by norm_num)
  have hfx : ContDiff ℝ 2 (partialX f) := hdf.clm_apply contDiff_const
  have hfy : ContDiff ℝ 2 (partialY f) := hdf.clm_apply contDiff_const
  have hxy : partialX (partialY f) = partialY (partialX f) := by
    funext z
    have hd := (hdf.differentiable (by norm_num) z).hasFDerivAt
    have hx := hd.clm_apply (hasFDerivAt_const ((0,1) : ℝ × ℝ) z)
    have hy := hd.clm_apply (hasFDerivAt_const ((1,0) : ℝ × ℝ) z)
    change fderiv ℝ (fun y => fderiv ℝ f y (0,1)) z (1,0) =
      fderiv ℝ (fun y => fderiv ℝ f y (1,0)) z (0,1)
    rw [hx.fderiv,hy.fderiv]
    simpa using (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)) (1,0) (0,1)
  have hrow (v : ℝ × ℝ) :
      (fun z => fderiv ℝ (fderiv ℝ f) z v) =
        fderiv ℝ (fun z => fderiv ℝ f z v) := by
    apply funext
    intro z
    apply ContinuousLinearMap.ext
    intro w
    have he := (hdf.differentiable (by norm_num) z).hasFDerivAt.clm_apply
      (hasFDerivAt_const v z)
    rw [he.fderiv]
    simpa only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply] using
      (hf.contDiffAt.isSymmSndFDerivAt (by norm_num) v w)
  have h2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 2*B := by
    apply planar_fderiv_clm_norm_le _ x (hdf.differentiable (by norm_num) x) B hB
    · exact (hb 1).derivative_bound
    · exact (hb 2).derivative_bound
  have hfx2 : ‖fderiv ℝ (fderiv ℝ (partialX f)) x‖ ≤ 2*B := by
    apply planar_fderiv_clm_norm_le _ x
      ((hfx.fderiv_right (m:=(1:ℕ∞ω)) (by norm_num)).differentiable (by norm_num) x) B hB
    · exact (hb 3).derivative_bound
    · exact (hb 4).derivative_bound
  have hfy2 : ‖fderiv ℝ (fderiv ℝ (partialY f)) x‖ ≤ 2*B := by
    apply planar_fderiv_clm_norm_le _ x
      ((hfy.fderiv_right (m:=(1:ℕ∞ω)) (by norm_num)).differentiable (by norm_num) x) B hB
    · change ‖fderiv ℝ (partialX (partialY f)) x‖ ≤ B
      rw [hxy]
      exact (hb 4).derivative_bound
    · exact (hb 5).derivative_bound
  have h3 := planar_fderiv_clm_norm_le (fderiv ℝ (fderiv ℝ f)) x
    (hd2f.differentiable (by norm_num) x) (2*B) (by positivity)
    (by rw [hrow (1,0)]; exact hfx2) (by rw [hrow (0,1)]; exact hfy2)
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    have h : ‖f x‖ ≤ B := (hb 0).value_bound
    linarith
  · rw [norm_iteratedFDeriv_one]
    have h : ‖fderiv ℝ f x‖ ≤ B := (hb 0).derivative_bound
    linarith
  · rw [spatial_norm_iteratedFDeriv_two]
    linarith
  · rw [← norm_iteratedFDeriv_fderiv (n:=2)]
    rw [← norm_iteratedFDeriv_fderiv (n:=1), norm_iteratedFDeriv_one]
    convert h3 using 1 <;> ring

end
end LSV
