import LSV.WeakTestFunctionalLinearity

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem fourierFilterOutputs_smooth (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (i : (Fin 2 → ℤ) × Bool) : ContDiff ℝ ∞ (fourierFilterOutputs Lx Ly a i) := by
  unfold fourierFilterOutputs
  split
  · exact (contDiff_const.mul (realFourierMode_smooth _ _ _ _ _)).add
      (contDiff_const.mul (realFourierMode_smooth _ _ _ _ _))
  · exact (contDiff_const.mul (realFourierMode_smooth _ _ _ _ _)).sub
      (contDiff_const.mul (realFourierMode_smooth _ _ _ _ _))

theorem fourierSpatialFilter_smooth (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) : ContDiff ℝ ∞ (fourierSpatialFilter Lx Ly a φ) := by
  rw [show fourierSpatialFilter Lx Ly a φ =
    finiteRankDensity Lx Ly (a.support.product (Finset.univ : Finset Bool))
      (fourierFilterTests Lx Ly) (fourierFilterOutputs Lx Ly a) φ
    from funext (fourierSpatialFilter_finiteRank Lx Ly a φ hφ)]
  unfold finiteRankDensity
  apply ContDiff.sum
  intro i _
  exact (fourierFilterOutputs_smooth Lx Ly a i).mul contDiff_const

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Every finite kernel output satisfies the weak identity by the already
proved identities of its sine and cosine modes and verified linearity. -/
theorem fourierFilterOutput_weak_identity (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t) (hterminal : β g.T=0)
    (a : (Fin 2 → ℤ) →₀ ℂ) (i : (Fin 2 → ℤ) × Bool) :
    S.weakTestFunctional L β β' (fourierFilterOutputs g.initial.Lx g.initial.Ly a i)=0 := by
  let F := realFourierMode g.initial.Lx g.initial.Ly (i.1 0) (i.1 1) false
  let G := realFourierMode g.initial.Lx g.initial.Ly (i.1 0) (i.1 1) true
  have hF : ContDiff ℝ ∞ F := realFourierMode_smooth _ _ _ _ _
  have hG : ContDiff ℝ ∞ G := realFourierMode_smooth _ _ _ _ _
  have hzF : S.weakTestFunctional L β β' F=0 :=
    S.actual_weak_identity_all_fourier hg L (i.1 0) (i.1 1) false β β' K hβ hβ' hderiv hterminal
  have hzG : S.weakTestFunctional L β β' G=0 :=
    S.actual_weak_identity_all_fourier hg L (i.1 0) (i.1 1) true β β' K hβ hβ' hderiv hterminal
  cases hi : i.2 with
  | false =>
    have he : fourierFilterOutputs g.initial.Lx g.initial.Ly a i =
        fun z => (a i.1).re*F z+(-(a i.1).im)*G z := by
      funext z
      simp only [fourierFilterOutputs,hi,Bool.false_eq_true,ite_false]
      dsimp [F,G]
      ring
    rw [he,S.weakTestFunctional_add hg L β β' hβ.continuous hβ'
      _ _ (contDiff_const.mul hF) (contDiff_const.mul hG),
      S.weakTestFunctional_const_mul L β β' _ F hF,
      S.weakTestFunctional_const_mul L β β' _ G hG,hzF,hzG]
    ring
  | true =>
    have he : fourierFilterOutputs g.initial.Lx g.initial.Ly a i =
        fun z => (a i.1).re*G z+(a i.1).im*F z := by
      funext z
      simp only [fourierFilterOutputs,hi,ite_true]
      rfl
    rw [he,S.weakTestFunctional_add hg L β β' hβ.continuous hβ'
      _ _ (contDiff_const.mul hG) (contDiff_const.mul hF),
      S.weakTestFunctional_const_mul L β β' _ G hG,
      S.weakTestFunctional_const_mul L β β' _ F hF,hzF,hzG]
    ring

/-- Actual finite Fourier convolutions have the weak identity, independently
of the test being approximated. The finite-rank representation is derived. -/
theorem fourierSpatialFilter_weak_identity (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t) (hterminal : β g.T=0)
    (a : (Fin 2 → ℤ) →₀ ℂ) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) :
    S.weakTestFunctional L β β' (fourierSpatialFilter g.initial.Lx g.initial.Ly a φ)=0 := by
  rw [show fourierSpatialFilter g.initial.Lx g.initial.Ly a φ =
    finiteRankDensity g.initial.Lx g.initial.Ly (a.support.product (Finset.univ : Finset Bool))
      (fourierFilterTests g.initial.Lx g.initial.Ly) (fourierFilterOutputs g.initial.Lx g.initial.Ly a) φ
    from funext (fourierSpatialFilter_finiteRank _ _ a φ hφ)]
  unfold finiteRankDensity
  rw [S.weakTestFunctional_finset_sum hg L β β' hβ.continuous hβ' _ _
    (fun i => (fourierFilterOutputs_smooth _ _ a i).mul contDiff_const)]
  apply Finset.sum_eq_zero
  intro i _
  have he : (fun z => fourierFilterOutputs g.initial.Lx g.initial.Ly a i z *
      densityTestPairing g.initial.Lx g.initial.Ly φ (fourierFilterTests g.initial.Lx g.initial.Ly i)) =
      fun z => densityTestPairing g.initial.Lx g.initial.Ly φ (fourierFilterTests g.initial.Lx g.initial.Ly i) *
        fourierFilterOutputs g.initial.Lx g.initial.Ly a i z := by funext z; ring
  rw [he,S.weakTestFunctional_const_mul L β β' _ _ (fourierFilterOutputs_smooth _ _ a i),
    S.fourierFilterOutput_weak_identity hg L β β' K hβ hβ' hderiv hterminal a i,mul_zero]
end SelectedFiniteDensitySequence
end
end LSV
