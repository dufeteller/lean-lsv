import LSV.SpatialSmoothCutoffBudgets
import LSV.SpatialCutoffPairingConvergence

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- The five differential jets of a two-dimensional diffusion test,
ordered as x,y,xx,xy,yy. No zeroth-order term is included. -/
def spatialDifferentialJet (φ : ℝ×ℝ→ℝ) (i : Fin 5) : ℝ×ℝ→ℝ :=
  spatialTestJet φ i.succ

/-- Concrete cutoffs have differential jets tending uniformly to zero.
The constant is fixed before the radius, the coefficients and their laws. -/
theorem spatialSmoothCutoff_differential_budget :
    ∃ B : ℝ,0≤B ∧ ∀ m i z,
      |spatialDifferentialJet (spatialSmoothCutoff m) i z|≤B/((m:ℝ)+1) := by
  obtain ⟨B₁,B₂,hB₁,hB₂,hb⟩:=scalarTightnessCutoff_derivative_budgets
  let B:=B₁+B₂+B₁^2
  have hB:0≤B:=by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro m i z
  let R:ℝ:=(m:ℝ)+1
  have hR:1≤R:=by dsimp [R]; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
  have hB1:B₁≤B:=by dsimp [B]; nlinarith [sq_nonneg B₁]
  have hB2:B₂≤B:=by dsimp [B]; nlinarith [sq_nonneg B₁]
  have hB11:B₁^2≤B:=by dsimp [B]; linarith
  have h0 (x : ℝ):|coefficientFactorCutoff m x|≤1:=by
    rw [abs_of_nonneg (coefficientFactorCutoff m).nonneg]
    exact (coefficientFactorCutoff m).le_one
  have h1 (x : ℝ):|deriv (coefficientFactorCutoff m) x|≤B₁/R:=(hb m x).1
  have h2 (x : ℝ):|deriv (deriv (coefficientFactorCutoff m)) x|≤B₂/R^2:=(hb m x).2
  have hdiv (C : ℝ) (hC:0≤C) : C/R^2≤C/R:=
    div_le_div_of_nonneg_left hC hRp (by nlinarith only [hR])
  have hx : |deriv (coefficientFactorCutoff m) z.1*coefficientFactorCutoff m z.2|≤B/R:=by
    rw [abs_mul]
    exact (mul_le_mul (h1 z.1) (h0 z.2) (abs_nonneg _) (div_nonneg hB₁ hRp.le)).trans
      (by simpa only [mul_one] using div_le_div_of_nonneg_right hB1 hRp.le)
  have hy : |coefficientFactorCutoff m z.1*deriv (coefficientFactorCutoff m) z.2|≤B/R:=by
    rw [abs_mul]
    exact (mul_le_mul (h0 z.1) (h1 z.2) (abs_nonneg _) (by norm_num)).trans
      (by simpa only [one_mul] using div_le_div_of_nonneg_right hB1 hRp.le)
  have hxx : |deriv (deriv (coefficientFactorCutoff m)) z.1*coefficientFactorCutoff m z.2|≤B/R:=by
    rw [abs_mul]
    exact (mul_le_mul (h2 z.1) (h0 z.2) (abs_nonneg _) (div_nonneg hB₂ (sq_nonneg _))).trans
      (by simpa only [mul_one] using (hdiv B₂ hB₂).trans (div_le_div_of_nonneg_right hB2 hRp.le))
  have hyy : |coefficientFactorCutoff m z.1*deriv (deriv (coefficientFactorCutoff m)) z.2|≤B/R:=by
    rw [abs_mul]
    exact (mul_le_mul (h0 z.1) (h2 z.2) (abs_nonneg _) (by norm_num)).trans
      (by simpa only [one_mul] using (hdiv B₂ hB₂).trans (div_le_div_of_nonneg_right hB2 hRp.le))
  have hxy : |deriv (coefficientFactorCutoff m) z.1*deriv (coefficientFactorCutoff m) z.2|≤B/R:=by
    rw [abs_mul]
    have hh:=mul_le_mul (h1 z.1) (h1 z.2) (abs_nonneg _) (div_nonneg hB₁ hRp.le)
    have he:(B₁/R)*(B₁/R)=B₁^2/R^2:=by field_simp
    rw [he] at hh
    exact hh.trans ((hdiv (B₁^2) (sq_nonneg _)).trans (div_le_div_of_nonneg_right hB11 hRp.le))
  unfold spatialDifferentialJet
  rw [spatialSmoothCutoff_jet m]
  fin_cases i
  · exact hx
  · exact hy
  · exact hxx
  · exact hxy
  · exact hyy

/-- The initial cutoff deficit tends to zero for an arbitrary probability
law. In particular no moment of the initial price is used. -/
theorem spatialSmoothCutoff_initial_deficit_tendsto (μ₀:ProbabilityMeasure (ℝ×ℝ)) :
    Tendsto (fun m=>1-∫z,spatialSmoothCutoff m z ∂(μ₀:Measure (ℝ×ℝ))) atTop (𝓝 0) := by
  have hh:=spatialCutoffTest_probability_pairing_tendsto μ₀ (fun _=>1)
    continuous_const 1 (fun _=>by norm_num)
  simp only [spatialCutoffTest,mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  have hconst : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  simpa using hconst.sub hh

/-- The cutoff vanishes at the boundary of the outer square used by a
stopped or killed diffusion. -/
theorem spatialSmoothCutoff_zero_of_outer (m:ℕ) (z:ℝ×ℝ)
    (hz:2*((m:ℝ)+1)≤|z.1| ∨ 2*((m:ℝ)+1)≤|z.2|) :
    spatialSmoothCutoff m z=0 := by
  rcases hz with hx|hy
  · have he:coefficientFactorCutoff m z.1=0:=scalarTightnessCutoff_zero m z.1 hx
    simp [spatialSmoothCutoff,he]
  · have he:coefficientFactorCutoff m z.2=0:=scalarTightnessCutoff_zero m z.2 hy
    simp [spatialSmoothCutoff,he]

end
end LSV
