import LSV.ScalarTightnessCutoff

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarCutoffTest (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  coefficientFactorCutoff n x * f x

theorem scalarCutoffTest_smooth_compact (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarCutoffTest n f) ∧ HasCompactSupport (scalarCutoffTest n f) :=
  ⟨(coefficientFactorCutoff n).contDiff.mul hf, (coefficientFactorCutoff n).hasCompactSupport.mul_right⟩

/-- Every cutoff test eventually agrees with the original test on a
neighbourhood of a fixed point. All spatial jets consequently agree there. -/
theorem scalarCutoffTest_eventuallyEq (f : ℝ → ℝ) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, scalarCutoffTest n f =ᶠ[𝓝 x] f := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with n hn
  have hball : x ∈ Metric.ball (0:ℝ) (coefficientFactorCutoff n).rIn := by
    change dist x 0 < (n:ℝ)+1
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith
  filter_upwards [(coefficientFactorCutoff n).eventuallyEq_one_of_mem_ball hball] with y hy
  change coefficientFactorCutoff n y * f y = f y
  rw [hy]
  exact one_mul _

theorem scalarCutoffTest_jet_tendsto (f : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun n => scalarCutoffTest n f x) atTop (𝓝 (f x)) ∧
    Tendsto (fun n => deriv (scalarCutoffTest n f) x) atTop (𝓝 (deriv f x)) ∧
    Tendsto (fun n => deriv (deriv (scalarCutoffTest n f)) x) atTop
      (𝓝 (deriv (deriv f) x)) := by
  have he := scalarCutoffTest_eventuallyEq f x
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.eq_of_nhds.symm))
  · exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.deriv_eq.symm))
  · exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.deriv.deriv_eq.symm))

theorem scalarCutoffTest_deriv (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (scalarCutoffTest n f) x =
      deriv (coefficientFactorCutoff n) x * f x + coefficientFactorCutoff n x * deriv f x := by
  have hχ : ContDiff ℝ ∞ (coefficientFactorCutoff n) := (coefficientFactorCutoff n).contDiff
  exact ((hχ.differentiable (by simp) x).hasDerivAt.mul
    (hf.differentiable (by simp) x).hasDerivAt).deriv

theorem scalarCutoffTest_second_deriv (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (deriv (scalarCutoffTest n f)) x =
      deriv (deriv (coefficientFactorCutoff n)) x * f x +
      2*deriv (coefficientFactorCutoff n) x * deriv f x +
      coefficientFactorCutoff n x * deriv (deriv f) x := by
  have hχ : ContDiff ℝ ∞ (coefficientFactorCutoff n) := (coefficientFactorCutoff n).contDiff
  have hχ' : ContDiff ℝ ∞ (deriv (coefficientFactorCutoff n)) := hχ.deriv'
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have he : deriv (scalarCutoffTest n f) = fun y =>
      deriv (coefficientFactorCutoff n) y*f y+coefficientFactorCutoff n y*deriv f y :=
    funext (scalarCutoffTest_deriv n f hf)
  rw [he]
  have hd := (((hχ'.differentiable (by simp) x).hasDerivAt.mul
    (hf.differentiable (by simp) x).hasDerivAt).add
      ((hχ.differentiable (by simp) x).hasDerivAt.mul
        (hf'.differentiable (by simp) x).hasDerivAt)).deriv
  calc
    _ = _ := hd
    _ = _ := by ring

/-- A bounded smooth test with bounded first two derivatives has compact
approximants with a common bound on all three jets. Only test functions
are assumed smooth here; no extra regularity is imposed on coefficients. -/
theorem scalarCutoffTest_uniform_jets (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (hb : ∀ x, |f x|+|deriv f x|+|deriv (deriv f) x| ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n x,
      |scalarCutoffTest n f x|+|deriv (scalarCutoffTest n f) x|+
        |deriv (deriv (scalarCutoffTest n f)) x| ≤ B := by
  obtain ⟨B₁,B₂,hB₁,hB₂,hχ⟩ := scalarTightnessCutoff_derivative_budgets
  have hC : 0 ≤ C := by
    linarith [hb 0, abs_nonneg (f 0), abs_nonneg (deriv f 0),
      abs_nonneg (deriv (deriv f) 0)]
  have hfb (x : ℝ) : |f x| ≤ C ∧ |deriv f x| ≤ C ∧ |deriv (deriv f) x| ≤ C := by
    have h := hb x
    have h0 := abs_nonneg (f x)
    have h1 := abs_nonneg (deriv f x)
    have h2 := abs_nonneg (deriv (deriv f) x)
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨C*(B₂+3*B₁+3), by positivity, ?_⟩
  intro n x
  have hχ0 : |coefficientFactorCutoff n x| ≤ 1 := by
    rw [abs_of_nonneg (coefficientFactorCutoff n).nonneg]
    exact (coefficientFactorCutoff n).le_one
  have hχ1 : |deriv (coefficientFactorCutoff n) x| ≤ B₁ :=
    (hχ n x).1.trans (div_le_self hB₁ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hχ2 : |deriv (deriv (coefficientFactorCutoff n)) x| ≤ B₂ :=
    (hχ n x).2.trans (div_le_self hB₂ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  have h0 : |scalarCutoffTest n f x| ≤ C := by
    change |coefficientFactorCutoff n x*f x| ≤ C
    rw [abs_mul]
    exact (mul_le_mul hχ0 (hfb x).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
  have h1 : |deriv (scalarCutoffTest n f) x| ≤ B₁*C+C := by
    rw [scalarCutoffTest_deriv n f hf]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have hleft := mul_le_mul hχ1 (hfb x).1 (abs_nonneg _) hB₁
    have hright := mul_le_mul hχ0 (hfb x).2.1 (abs_nonneg _) zero_le_one
    nlinarith
  have h2 : |deriv (deriv (scalarCutoffTest n f)) x| ≤ B₂*C+2*B₁*C+C := by
    rw [scalarCutoffTest_second_deriv n f hf]
    apply (abs_add_le _ _).trans
    have hh := abs_add_le
      (deriv (deriv (coefficientFactorCutoff n)) x*f x)
      (2*deriv (coefficientFactorCutoff n) x*deriv f x)
    simp only [abs_mul, show |(2:ℝ)| = 2 by norm_num] at hh ⊢
    have hleft := mul_le_mul hχ2 (hfb x).1 (abs_nonneg _) hB₂
    have hmiddle := mul_le_mul hχ1 (hfb x).2.1 (abs_nonneg _) hB₁
    have hright := mul_le_mul hχ0 (hfb x).2.2 (abs_nonneg _) zero_le_one
    nlinarith
  nlinarith

end
end LSV
