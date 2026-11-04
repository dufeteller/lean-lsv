import LSV.SpatialSmoothCutoffApproximation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace LSV
noncomputable section

theorem partialX_separated_product (f g : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialX (fun z : ℝ×ℝ=>f z.1*g z.2)=fun z=>deriv f z.1*g z.2 := by
  funext z
  exact (smooth_slice_derivative_x _ ((hf.comp contDiff_fst).mul (hg.comp contDiff_snd)) z.1 z.2).unique
    (((hf.differentiable (by simp)).differentiableAt.hasDerivAt).mul_const (g z.2))

theorem partialY_separated_product (f g : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialY (fun z : ℝ×ℝ=>f z.1*g z.2)=fun z=>f z.1*deriv g z.2 := by
  funext z
  exact (smooth_slice_derivative_y _ ((hf.comp contDiff_fst).mul (hg.comp contDiff_snd)) z.1 z.2).unique
    (((hg.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul (f z.1))

theorem spatialSmoothCutoff_jet (m : ℕ) :
    spatialTestJet (spatialSmoothCutoff m)=
      ![spatialSmoothCutoff m,
        fun z=>deriv (coefficientFactorCutoff m) z.1*coefficientFactorCutoff m z.2,
        fun z=>coefficientFactorCutoff m z.1*deriv (coefficientFactorCutoff m) z.2,
        fun z=>deriv (deriv (coefficientFactorCutoff m)) z.1*coefficientFactorCutoff m z.2,
        fun z=>deriv (coefficientFactorCutoff m) z.1*deriv (coefficientFactorCutoff m) z.2,
        fun z=>coefficientFactorCutoff m z.1*deriv (deriv (coefficientFactorCutoff m)) z.2] := by
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff m):=(coefficientFactorCutoff m).contDiff
  have hd : ContDiff ℝ ∞ (deriv (coefficientFactorCutoff m)):=hs.deriv'
  have hx:=partialX_separated_product _ _ hs hs
  have hy:=partialY_separated_product _ _ hs hs
  change partialX (spatialSmoothCutoff m)=_ at hx
  change partialY (spatialSmoothCutoff m)=_ at hy
  unfold spatialTestJet
  rw [hx,hy,partialX_separated_product _ _ hd hs,
    partialY_separated_product _ _ hd hs,partialY_separated_product _ _ hs hd]

/-- A single derivative budget works for every cutoff radius. -/
theorem spatialSmoothCutoff_uniform_jet_bound :
    ∃ A : ℝ,0≤A ∧ ∀ m i z,|spatialTestJet (spatialSmoothCutoff m) i z|≤A := by
  obtain ⟨B₁,B₂,hB₁,hB₂,hb⟩:=scalarTightnessCutoff_derivative_budgets
  let A:=1+B₁+B₂+B₁^2
  have hA : 0≤A:=by dsimp [A]; positivity
  have h0 (m : ℕ) (x : ℝ) : |coefficientFactorCutoff m x|≤1:=by
    rw [abs_of_nonneg (coefficientFactorCutoff m).nonneg]
    exact (coefficientFactorCutoff m).le_one
  have h1 (m : ℕ) (x : ℝ) : |deriv (coefficientFactorCutoff m) x|≤B₁:=by
    exact (hb m x).1.trans (div_le_self hB₁ (by have hn:=Nat.cast_nonneg (α:=ℝ) m; linarith : (1:ℝ)≤(m:ℝ)+1))
  have h2 (m : ℕ) (x : ℝ) : |deriv (deriv (coefficientFactorCutoff m)) x|≤B₂:=by
    exact (hb m x).2.trans (div_le_self hB₂ (by nlinarith [sq_nonneg (m:ℝ),Nat.cast_nonneg (α:=ℝ) m] : (1:ℝ)≤((m:ℝ)+1)^2))
  refine ⟨A,hA,?_⟩
  intro m i z
  rw [spatialSmoothCutoff_jet m]
  have hA0 : 1≤A:=by dsimp [A]; nlinarith [sq_nonneg B₁]
  have hA1 : B₁≤A:=by dsimp [A]; nlinarith [sq_nonneg B₁]
  have hA2 : B₂≤A:=by dsimp [A]; nlinarith [sq_nonneg B₁]
  have hA11 : B₁*B₁≤A:=by dsimp [A]; nlinarith
  have mulB (f g : ℝ) (B C : ℝ) (hf : |f|≤B) (hg : |g|≤C) : |f*g|≤B*C:=by
    rw [abs_mul]
    exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)
  fin_cases i
  · change |spatialSmoothCutoff m z|≤A
    rw [abs_of_nonneg (spatialSmoothCutoff_bounds m z).1]
    exact (spatialSmoothCutoff_bounds m z).2.trans hA0
  · exact (mulB _ _ _ _ (h1 m z.1) (h0 m z.2)).trans (by simpa using hA1)
  · exact (mulB _ _ _ _ (h0 m z.1) (h1 m z.2)).trans (by simpa using hA1)
  · exact (mulB _ _ _ _ (h2 m z.1) (h0 m z.2)).trans (by simpa using hA2)
  · exact (mulB _ _ _ _ (h1 m z.1) (h1 m z.2)).trans hA11
  · exact (mulB _ _ _ _ (h0 m z.1) (h2 m z.2)).trans (by simpa using hA2)

/-- Every bounded smooth second-order test admits genuine compact smooth
approximants with a common derivative budget and pointwise convergence of
all derivatives used by the LSV generator. -/
theorem spatialCutoffTest_uniform_jet_bound (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (B : ℝ) (hB : 0≤B) (hb : ∀ i z,|spatialTestJet φ i z|≤B) :
    ∃ M : ℝ,0≤M ∧ ∀ m i z,|spatialTestJet (spatialCutoffTest m φ) i z|≤M := by
  obtain ⟨A,hA,hc⟩:=spatialSmoothCutoff_uniform_jet_bound
  exact ⟨4*A*B,by positivity,fun m=>spatialTestJet_mul_bound _ _
    (spatialSmoothCutoff_smooth m) hφ A B hA hB (hc m) hb⟩

end
end LSV
