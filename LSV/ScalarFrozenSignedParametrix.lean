import LSV.GaussianSignedPicardSeries
import LSV.ScalarFrozenGaussianJointMeasurable

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarFrozenSignedKernel (a : ℝ × ℝ → ℝ) : SignedParabolicKernel :=
  fun w=>scalarTerminalFrozenGaussian a w.1.1 w.1.2 w.2.1 w.2.2

def scalarFrozenSignedDefect (a : ℝ × ℝ → ℝ) : SignedParabolicKernel :=
  fun w=>scalarTerminalDefect a w.1.1 w.1.2 w.2.1 w.2.2

def scalarFrozenLeadingBudget (lo hi T : ℝ) : ℝ :=
  (Real.sqrt 2*scalarGaussianPolynomialConstant 0)*scalarFrozenEnvelopeConstant lo hi T

def scalarFrozenDefectBudget (lo hi T : ℝ) (K : ℝ≥0) : ℝ :=
  Real.sqrt Real.pi*((K : ℝ)/2*scalarFrozenDefectConstant lo hi T)

theorem scalarFrozenLeadingBudget_nonneg (lo hi T : ℝ) :
    0≤scalarFrozenLeadingBudget lo hi T := by
  unfold scalarFrozenLeadingBudget scalarGaussianPolynomialConstant scalarFrozenEnvelopeConstant
  positivity

theorem scalarFrozenDefectBudget_nonneg (lo hi T : ℝ) (K : ℝ≥0) :
    0≤scalarFrozenDefectBudget lo hi T K :=
  mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
    (scalarFrozenDefectConstant_nonnegative lo hi T))

theorem gaussianTimeKernel_half_normalize (C τ : ℝ) (hτ : 0<τ) :
    (Real.sqrt Real.pi*C)*gaussianTimeKernel (1/2) τ=C/Real.sqrt τ := by
  rw [gaussianTimeKernel_half,show (-1/2 : ℝ)=-(1/2) by norm_num,
    Real.rpow_neg hτ.le,← Real.sqrt_eq_rpow]
  have hpi : Real.sqrt Real.pi≠0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp

/-- The leading terminal-frozen Gaussian satisfies the same envelope as
all subsequent signed convolutions. The variance depending on y is not
treated as a spatially constant Gaussian. -/
theorem scalarFrozenSignedKernel_gaussian_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi) :
    HasGaussianKernelBound (scalarFrozenSignedKernel a) T (4*hi) 1
      (scalarFrozenLeadingBudget lo hi T) := by
  intro s t hs hst ht x y
  have hb' : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi :=
    fun u hu z=>hb u ⟨hs.trans hu.1,hu.2.trans ht⟩ z
  have hVb := scalarFrozenVariance_bounds a ha s t y lo hi hst.le (fun u hu=>hb' u hu y)
  have hV := scalarFrozenVariance_pos a ha s t y lo hi hst hlo (fun u hu=>hb' u hu y)
  have hfirst := scalarGaussian_polynomial_enlargement 0 (y+scalarFrozenVariance a s t y/2)
    (scalarFrozenVariance a s t y) x hV
  simp only [pow_zero,one_mul,mul_one] at hfirst
  have henv := scalarGaussian_shift_variance_envelope lo hi T (t-s)
    (scalarFrozenVariance a s t y) x y hlo (sub_pos.mpr hst) (by linarith) hVb.1 hVb.2
  have hhi : 0<hi := hlo.trans_le ((hb' s ⟨le_rfl,hst.le⟩ x).1.trans (hb' s ⟨le_rfl,hst.le⟩ x).2)
  have hh := hfirst.trans (mul_le_mul_of_nonneg_left henv (by
    have := (scalarGaussianPolynomialConstant_pos 0).le
    positivity))
  rw [← gaussianHeatKernel_sub_eq_pdf (4*hi*(t-s)) x y (by positivity)] at hh
  simpa only [HasGaussianKernelBound,scalarFrozenSignedKernel,scalarTerminalFrozenGaussian,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianSpaceTimeKernel,gaussianTimeKernel_one,
    one_mul,scalarFrozenLeadingBudget,mul_assoc] using hh

theorem scalarFrozenSignedDefect_gaussian_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z))) :
    HasGaussianKernelBound (scalarFrozenSignedDefect a) T (4*hi) (1/2)
      (scalarFrozenDefectBudget lo hi T K) := by
  intro s t hs hst ht x y
  have hb' : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi :=
    fun u hu z=>hb u ⟨hs.trans hu.1,hu.2.trans ht⟩ z
  have hhi : 0<hi := hlo.trans_le ((hb' s ⟨le_rfl,hst.le⟩ x).1.trans (hb' s ⟨le_rfl,hst.le⟩ x).2)
  have hh := scalarTerminalDefect_gaussian_bound a ha s t x y lo hi T hst hlo (by linarith) hb'
    K (hK s ⟨hs,hst.le.trans ht⟩)
  rw [← gaussianHeatKernel_sub_eq_pdf (4*hi*(t-s)) x y (by positivity)] at hh
  change |scalarTerminalDefect a s t x y|≤
    scalarFrozenDefectBudget lo hi T K*(gaussianTimeKernel (1/2) (t-s)*gaussianHeatKernel _ _)
  rw [← mul_assoc,scalarFrozenDefectBudget,gaussianTimeKernel_half_normalize _ _ (sub_pos.mpr hst)]
  exact hh

/-- The signed parametrix is constructed directly from the original
measurable coefficient. No density, solution kernel, convergence of a
series, or regularity in time occurs among the premises. -/
def scalarSignedParametrix (a : ℝ × ℝ → ℝ) : SignedParabolicKernel :=
  signedPicardKernel (scalarFrozenSignedKernel a) (scalarFrozenSignedDefect a)

theorem scalarSignedParametrix_measurable (a : ℝ × ℝ → ℝ) (ha : Measurable a) :
    Measurable (scalarSignedParametrix a) :=
  signedPicardKernel_measurable _ _ (scalarTerminalFrozenGaussian_joint_measurable a ha)
    (scalarTerminalDefect_joint_measurable a ha)

theorem scalarSignedParametrix_summable
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Summable (fun n=>signedParabolicPicard (scalarFrozenSignedKernel a)
      (scalarFrozenSignedDefect a) n ((s,t),(x,y))) := by
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ x).1.trans (hb s ⟨hs,hst.le.trans ht⟩ x).2)
  exact signedParabolicPicard_summable _ _ (scalarTerminalFrozenGaussian_joint_measurable a ha)
    (scalarTerminalDefect_joint_measurable a ha) T (4*hi)
    (scalarFrozenLeadingBudget lo hi T) (scalarFrozenDefectBudget lo hi T K) (by positivity)
    (scalarFrozenLeadingBudget_nonneg lo hi T) (scalarFrozenDefectBudget_nonneg lo hi T K)
    (scalarFrozenSignedKernel_gaussian_bound a ha lo hi T hlo hb)
    (scalarFrozenSignedDefect_gaussian_bound a ha lo hi T hlo hb K hK) s t x y hs hst ht

theorem scalarSignedParametrix_small_time
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (hτ : t-s≤1) :
    |scalarSignedParametrix a ((s,t),(x,y))-scalarTerminalFrozenGaussian a s t x y|≤
      scalarFrozenLeadingBudget lo hi T*gaussianTimeCorrectionBudget (scalarFrozenDefectBudget lo hi T K)*
        Real.sqrt (t-s)*gaussianHeatKernel (4*hi*(t-s)) (x-y) := by
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ x).1.trans (hb s ⟨hs,hst.le.trans ht⟩ x).2)
  exact signedPicardKernel_small_time _ _ (scalarTerminalFrozenGaussian_joint_measurable a ha)
    (scalarTerminalDefect_joint_measurable a ha) T (4*hi)
    (scalarFrozenLeadingBudget lo hi T) (scalarFrozenDefectBudget lo hi T K) (by positivity)
    (scalarFrozenLeadingBudget_nonneg lo hi T) (scalarFrozenDefectBudget_nonneg lo hi T K)
    (scalarFrozenSignedKernel_gaussian_bound a ha lo hi T hlo hb)
    (scalarFrozenSignedDefect_gaussian_bound a ha lo hi T hlo hb K hK) s t x y hs hst ht hτ

end
end LSV
