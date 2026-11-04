import LSV.SpatialSmoothCutoffApproximation
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- A concrete smooth convex interpolation between f and its outside
constant. The cutoff is one on the closed ball of radius m+1. -/
def spatialCompactLocalization (m : ℕ) (c : ℝ) (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  spatialSmoothCutoff m z*(f z-c)+c

theorem spatialCompactLocalization_convex (m : ℕ) (c : ℝ) (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) :
    spatialCompactLocalization m c f z=
      spatialSmoothCutoff m z*f z+(1-spatialSmoothCutoff m z)*c := by
  unfold spatialCompactLocalization
  ring

theorem spatialSmoothCutoff_one_on_closedBall (m : ℕ) (z : ℝ×ℝ)
    (hz : z∈Metric.closedBall 0 ((m:ℝ)+1)) : spatialSmoothCutoff m z=1 := by
  have hn : ‖z‖≤(m:ℝ)+1:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have h1 : |z.1|≤(m:ℝ)+1:=by
    have hh : |z.1|≤‖z‖:=by simpa only [Real.norm_eq_abs] using norm_fst_le z
    exact hh.trans hn
  have h2 : |z.2|≤(m:ℝ)+1:=by
    have hh : |z.2|≤‖z‖:=by simpa only [Real.norm_eq_abs] using norm_snd_le z
    exact hh.trans hn
  have hx : coefficientFactorCutoff m z.1=1:=
    (coefficientFactorCutoff m).one_of_mem_closedBall (by simpa [coefficientFactorCutoff,Real.dist_eq] using h1)
  have hy : coefficientFactorCutoff m z.2=1:=
    (coefficientFactorCutoff m).one_of_mem_closedBall (by simpa [coefficientFactorCutoff,Real.dist_eq] using h2)
  simp [spatialSmoothCutoff,hx,hy]

theorem spatialCompactLocalization_eq_on_closedBall (m : ℕ) (c : ℝ) (f : ℝ×ℝ→ℝ)
    (z : ℝ×ℝ) (hz : z∈Metric.closedBall 0 ((m:ℝ)+1)) :
    spatialCompactLocalization m c f z=f z := by
  simp [spatialCompactLocalization,spatialSmoothCutoff_one_on_closedBall m z hz]

theorem spatialCompactLocalization_contDiff_one (m : ℕ) (c : ℝ) (f : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (spatialCompactLocalization m c f) :=
  (((spatialSmoothCutoff_smooth m).of_le (by simp)).mul (hf.sub contDiff_const)).add contDiff_const

/-- Quantitative globalization of a local C1 budget. The constants depend
only on m, the outside value and the given bound, not on the field f. -/
theorem spatialCompactLocalization_uniform_C1_budget (m : ℕ) (c B : ℝ) (hB : 0≤B) :
    ∃K : ℝ,0≤K ∧ ∀f : ℝ×ℝ→ℝ,ContDiff ℝ 1 f→
      (∀z∈tsupport (spatialSmoothCutoff m),‖f z‖≤B ∧ ‖fderiv ℝ f z‖≤B)→
      (∀z,‖spatialCompactLocalization m c f z‖≤K ∧
        ‖fderiv ℝ (spatialCompactLocalization m c f) z‖≤K) ∧
      LipschitzWith K.toNNReal (spatialCompactLocalization m c f) := by
  have hχ:=spatialSmoothCutoff_smooth m
  have hχd : Differentiable ℝ (spatialSmoothCutoff m):=hχ.differentiable (by simp)
  obtain ⟨D,hD⟩:=(show ContDiff ℝ ∞ (fderiv ℝ (spatialSmoothCutoff m)) from
    hχ.fderiv_right (by simp)).continuous.bounded_above_of_compact_support
    ((spatialSmoothCutoff_compact m).fderiv ℝ)
  let K:=B+2*|c|+B+(B+|c|)*|D|
  have hK : 0≤K:=by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro f hf hb
  have hfd:=hf.differentiable (by norm_num)
  have hder (z) : fderiv ℝ (spatialCompactLocalization m c f) z=
      spatialSmoothCutoff m z • fderiv ℝ f z+
        (f z-c) • fderiv ℝ (spatialSmoothCutoff m) z := by
    unfold spatialCompactLocalization
    rw [fderiv_add_const,fderiv_fun_mul (hχd z) ((hfd z).sub_const c),fderiv_sub_const]
  have hall (z) : ‖spatialCompactLocalization m c f z‖≤K ∧
      ‖fderiv ℝ (spatialCompactLocalization m c f) z‖≤K := by
    by_cases hz : z∈tsupport (spatialSmoothCutoff m)
    · have hχb : ‖spatialSmoothCutoff m z‖≤1:=by
        rw [Real.norm_of_nonneg (spatialSmoothCutoff_bounds m z).1]
        exact (spatialSmoothCutoff_bounds m z).2
      have hc : ‖f z-c‖≤B+|c|:=by
        exact (norm_sub_le _ _).trans (add_le_add (hb z hz).1 le_rfl)
      have hd : ‖fderiv ℝ (spatialSmoothCutoff m) z‖≤|D|:=(hD z).trans (le_abs_self D)
      constructor
      · unfold spatialCompactLocalization
        calc
          _≤‖spatialSmoothCutoff m z‖*‖f z-c‖+|c|:=by
            simpa only [norm_mul,Real.norm_eq_abs] using norm_add_le
              (spatialSmoothCutoff m z*(f z-c)) c
          _≤1*(B+|c|)+|c|:=by gcongr
          _≤K:=by dsimp [K]; nlinarith [mul_nonneg (show 0≤B+|c| by positivity) (abs_nonneg D)]
      · rw [hder]
        calc
          _≤‖spatialSmoothCutoff m z‖*‖fderiv ℝ f z‖+
              ‖f z-c‖*‖fderiv ℝ (spatialSmoothCutoff m) z‖:=by
            simpa only [norm_smul] using norm_add_le
              (spatialSmoothCutoff m z • fderiv ℝ f z)
              ((f z-c) • fderiv ℝ (spatialSmoothCutoff m) z)
          _≤1*B+(B+|c|)*|D|:=by gcongr; exact (hb z hz).2
          _≤K:=by dsimp [K]; nlinarith [abs_nonneg c]
    · have hzero:=image_eq_zero_of_notMem_tsupport hz
      have hd:=fderiv_of_notMem_tsupport (𝕜:=ℝ) hz
      simp only [spatialCompactLocalization,hzero,zero_mul,zero_add]
      constructor
      · dsimp [K]; nlinarith [abs_nonneg c,mul_nonneg (show 0≤B+|c| by positivity) (abs_nonneg D)]
      · rw [hder,hzero,hd,zero_smul,smul_zero,add_zero,norm_zero]
        exact hK
  refine ⟨hall,?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((spatialCompactLocalization_contDiff_one m c f hf).differentiable (by norm_num))
  intro z
  change ‖fderiv ℝ (spatialCompactLocalization m c f) z‖≤(K.toNNReal:ℝ)
  simpa [Real.toNNReal_of_nonneg hK] using (hall z).2

end
end LSV
