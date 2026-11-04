import LSV.ScalarFrozenGaussianNearDiagonal
import LSV.ScalarFrozenSignedParametrix

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform absolute size of the signed correction on time intervals of length at most one. -/
def scalarSignedCorrectionConstant (lo hi T : ℝ) (K : ℝ≥0) : ℝ :=
  scalarFrozenLeadingBudget lo hi T*
    gaussianTimeCorrectionBudget (scalarFrozenDefectBudget lo hi T K)/Real.sqrt (8*Real.pi*hi)

theorem scalarSignedCorrectionConstant_nonneg (lo hi T : ℝ) (K : ℝ≥0) :
    0≤scalarSignedCorrectionConstant lo hi T K :=
  div_nonneg (mul_nonneg (scalarFrozenLeadingBudget_nonneg lo hi T)
    (gaussianTimeCorrectionBudget_nonneg _)) (Real.sqrt_nonneg _)

/-- Explicit positive short-time threshold for domination of the signed correction by
one half of the leading Gaussian near the diagonal. -/
def scalarSignedNearDiagonalTime (lo hi T r : ℝ) (K : ℝ≥0) : ℝ :=
  min 1 ((scalarFrozenNearDiagonalConstant lo hi T r/
    (2*(scalarSignedCorrectionConstant lo hi T K+1)))^2)

theorem scalarSignedNearDiagonalTime_pos (lo hi T r : ℝ) (K : ℝ≥0) (hhi : 0<hi) :
    0<scalarSignedNearDiagonalTime lo hi T r K := by
  have hc := scalarFrozenNearDiagonalConstant_pos lo hi T r hhi
  have hB := scalarSignedCorrectionConstant_nonneg lo hi T K
  unfold scalarSignedNearDiagonalTime
  positivity

theorem scalarSignedParametrix_correction_uniform
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (hτ : t-s≤1) :
    |scalarSignedParametrix a ((s,t),(x,y))-scalarTerminalFrozenGaussian a s t x y|≤
      scalarSignedCorrectionConstant lo hi T K := by
  have htime : 0<t-s := sub_pos.mpr hst
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ x).1.trans
    (hb s ⟨hs,hst.le.trans ht⟩ x).2)
  have hp := gaussianPDFReal_uniform_bound 0 (Real.toNNReal (4*hi*(t-s)))
    (4*hi*(t-s)) (by positivity) (by rw [Real.coe_toNNReal _ (by positivity)]) (x-y)
  rw [← gaussianHeatKernel_eq_pdf _ _ (by positivity)] at hp
  have h := (scalarSignedParametrix_small_time a ha lo hi T hlo hb K hK s t x y hs hst ht hτ).trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg
      (mul_nonneg (scalarFrozenLeadingBudget_nonneg lo hi T)
        (gaussianTimeCorrectionBudget_nonneg _)) (Real.sqrt_nonneg _)))
  have hsqrt : Real.sqrt (2*Real.pi*(4*hi*(t-s)))=
      Real.sqrt (8*Real.pi*hi)*Real.sqrt (t-s) := by
    rw [show 2*Real.pi*(4*hi*(t-s))=(8*Real.pi*hi)*(t-s) by ring,
      Real.sqrt_mul (by positivity)]
  rw [hsqrt] at h
  convert h using 1
  unfold scalarSignedCorrectionConstant
  field_simp

/-- The actually summed signed Picard series is strictly positive in an explicit
short-time near-diagonal region. This is not yet global positivity or identification
with the transition law. -/
theorem scalarSignedParametrix_near_diagonal_lower
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T r : ℝ) (hlo : 0<lo) (hr : 0≤r)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T)
    (hsmall : t-s≤scalarSignedNearDiagonalTime lo hi T r K)
    (hxy : |x-y|≤r*Real.sqrt (t-s)) :
    scalarFrozenNearDiagonalConstant lo hi T r/(2*Real.sqrt (t-s))≤
      scalarSignedParametrix a ((s,t),(x,y)) := by
  have htime : 0<t-s := sub_pos.mpr hst
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ x).1.trans
    (hb s ⟨hs,hst.le.trans ht⟩ x).2)
  have hc := scalarFrozenNearDiagonalConstant_pos lo hi T r hhi
  have hB := scalarSignedCorrectionConstant_nonneg lo hi T K
  have hsqrt := Real.sqrt_pos.mpr htime
  unfold scalarSignedNearDiagonalTime at hsmall
  have h1 : t-s≤1 := hsmall.trans (min_le_left _ _)
  have h2 : t-s≤(scalarFrozenNearDiagonalConstant lo hi T r/
      (2*(scalarSignedCorrectionConstant lo hi T K+1)))^2 := hsmall.trans (min_le_right _ _)
  have hroot : Real.sqrt (t-s)≤scalarFrozenNearDiagonalConstant lo hi T r/
      (2*(scalarSignedCorrectionConstant lo hi T K+1)) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,h2⟩
  have hroot' := (le_div_iff₀ (by positivity :
    0<2*(scalarSignedCorrectionConstant lo hi T K+1))).mp hroot
  have herr := scalarSignedParametrix_correction_uniform a ha lo hi T hlo hb K hK
    s t x y hs hst ht h1
  have hleading := scalarTerminalFrozenGaussian_near_diagonal_lower a ha s t x y lo hi T r
    hst hlo hr (by linarith) (fun u hu=>hb u ⟨hs.trans hu.1,hu.2.trans ht⟩ y) hxy
  have hgap := (abs_le.mp herr).1
  have hBdiv : scalarSignedCorrectionConstant lo hi T K≤
      scalarFrozenNearDiagonalConstant lo hi T r/(2*Real.sqrt (t-s)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hsplit : scalarFrozenNearDiagonalConstant lo hi T r/Real.sqrt (t-s)=
      2*(scalarFrozenNearDiagonalConstant lo hi T r/(2*Real.sqrt (t-s))) := by ring
  rw [hsplit] at hleading
  linarith

theorem scalarSignedParametrix_near_diagonal_pos
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T r : ℝ) (hlo : 0<lo) (hr : 0≤r)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T)
    (hsmall : t-s≤scalarSignedNearDiagonalTime lo hi T r K)
    (hxy : |x-y|≤r*Real.sqrt (t-s)) :
    0<scalarSignedParametrix a ((s,t),(x,y)) := by
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ x).1.trans
    (hb s ⟨hs,hst.le.trans ht⟩ x).2)
  exact (div_pos (scalarFrozenNearDiagonalConstant_pos lo hi T r hhi)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hst)))).trans_le
    (scalarSignedParametrix_near_diagonal_lower a ha lo hi T r hlo hr hb K hK
      s t x y hs hst ht hsmall hxy)

end
end LSV
