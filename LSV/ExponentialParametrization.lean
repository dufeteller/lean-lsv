import LSV.DiscreteEntropy

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- The normalizer and density are constructed from the potential; neither
positivity nor a marginal identity is supplied as a premise. -/
def expPartition (Ly : ℝ) (z : ℝ × ℝ → ℝ) : ℝ → ℝ :=
  marginal Ly (fun w => Real.exp (z w))
def expDensity (Ly : ℝ) (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  q w.1*Real.exp (z w)/expPartition Ly z w.1

theorem expPartition_pos (Ly : ℝ) (hLy : 0 < Ly) (z : ℝ × ℝ → ℝ)
    (hz : Continuous z) (x : ℝ) : 0 < expPartition Ly z x := by
  have hi := positive_period_integral (fun y => Real.exp (z (x,y))) Ly hLy
    ((Real.continuous_exp.comp hz).comp (continuous_const.prodMk continuous_id))
    (fun _ => Real.exp_pos _)
  simpa only [expPartition,marginal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hLy.le] using hi

theorem expDensity_pos (Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : ∀ x, 0 < q x) (hz : Continuous z) (w : ℝ × ℝ) :
    0 < expDensity Ly q z w :=
  div_pos (mul_pos (hq _) (Real.exp_pos _)) (expPartition_pos Ly hLy z hz _)

theorem expPartition_smooth (Ly : ℝ) (z : ℝ × ℝ → ℝ)
    (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ (expPartition Ly z) :=
  smooth_marginal Ly _ hz.exp

theorem expDensity_smooth (Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (expDensity Ly q z) :=
  ((hq.comp contDiff_fst).mul hz.exp).div
    ((expPartition_smooth Ly z hz).comp contDiff_fst)
    (fun w => ne_of_gt (expPartition_pos Ly hLy z hz.continuous w.1))

theorem expPartition_periodic (Lx Ly : ℝ) (z : ℝ × ℝ → ℝ)
    (hz : PeriodicXY z Lx Ly) : Function.Periodic (expPartition Ly z) Lx :=
  periodic_marginal _ Lx Ly (fun y x => congrArg Real.exp (hz.1 y x))

theorem expDensity_periodic (Lx Ly : ℝ) (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : Function.Periodic q Lx) (hz : PeriodicXY z Lx Ly) :
    PeriodicXY (expDensity Ly q z) Lx Ly :=
  ((periodic_liftX q Lx Ly hq).mul (hz.map Real.exp)).div
    (periodic_liftX _ Lx Ly (expPartition_periodic Lx Ly z hz))

/-- Exact scalar marginal, for every potential, not only at a solution of
an algebraic or differential equation. -/
theorem expDensity_marginal (Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ)
    (z : ℝ × ℝ → ℝ) (hz : Continuous z) (x : ℝ) :
    marginal Ly (expDensity Ly q z) x = q x := by
  have hZ := ne_of_gt (expPartition_pos Ly hLy z hz x)
  dsimp [marginal,expDensity]
  rw [integral_div,integral_const_mul]
  change q x*expPartition Ly z x/expPartition Ly z x=q x
  field_simp

/-- Total mass is inherited from the scalar marginal, without normalizing
the spatial Lebesgue measure on either circle. -/
theorem expDensity_mass (Lx Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ)
    (z : ℝ × ℝ → ℝ) (hz : Continuous z) :
    rectIntegral Lx Ly (fun x y => expDensity Ly q z (x,y)) = ∫ x in Icc 0 Lx, q x := by
  unfold rectIntegral
  apply integral_congr_ae
  exact ae_of_all _ (fun x => expDensity_marginal Ly hLy q z hz x)

theorem expDensity_log_ratio (Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ)
    (z : ℝ × ℝ → ℝ) (hq : ∀ x, 0 < q x) (hz : Continuous z) (w : ℝ × ℝ) :
    Real.log (expDensity Ly q z w/q w.1) = z w-Real.log (expPartition Ly z w.1) := by
  have hqn := ne_of_gt (hq w.1)
  have hZn := ne_of_gt (expPartition_pos Ly hLy z hz w.1)
  have he : expDensity Ly q z w/q w.1 = Real.exp (z w)/expPartition Ly z w.1 := by
    dsimp [expDensity]
    field_simp
  rw [he,Real.log_div (ne_of_gt (Real.exp_pos _)) hZn,Real.log_exp]

/-- Adding any x-only gauge leaves the constructed density unchanged. -/
theorem expDensity_gauge (Ly : ℝ) (q c : ℝ → ℝ) (z : ℝ × ℝ → ℝ) :
    expDensity Ly q (fun w => z w+c w.1) = expDensity Ly q z := by
  funext w
  have hZ : expPartition Ly (fun w => z w+c w.1) w.1 =
      expPartition Ly z w.1*Real.exp (c w.1) := by
    unfold expPartition marginal
    simp_rw [Real.exp_add]
    exact integral_mul_const _ _
  dsimp [expDensity]
  rw [hZ,Real.exp_add]
  field_simp [ne_of_gt (Real.exp_pos (c w.1))]

/-- Continuity of the ACTUAL nonlinear normalizer in arbitrary finite
parameters, obtained from compact parametric integration. -/
theorem expPartition_parameter_continuous {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [LocallyCompactSpace E]
    (Ly : ℝ) (Z : E → ℝ × ℝ → ℝ)
    (hZ : Continuous (fun w : E × (ℝ × ℝ) => Z w.1 w.2)) :
    Continuous (fun w : E × ℝ => expPartition Ly (Z w.1) w.2) := by
  apply continuous_parametric_integral_of_continuous (μ := volume) (s := Icc 0 Ly) _ isCompact_Icc
  exact Real.continuous_exp.comp
    (hZ.comp ((continuous_fst.fst).prodMk (continuous_fst.snd.prodMk continuous_snd)))

theorem expDensity_parameter_continuous {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [LocallyCompactSpace E]
    (Ly : ℝ) (hLy : 0 < Ly) (q : ℝ → ℝ) (Z : E → ℝ × ℝ → ℝ)
    (hq : Continuous q) (hZ : Continuous (fun w : E × (ℝ × ℝ) => Z w.1 w.2)) :
    Continuous (fun w : E × (ℝ × ℝ) => expDensity Ly q (Z w.1) w.2) := by
  apply ((hq.comp continuous_snd.fst).mul (Real.continuous_exp.comp hZ)).div
    ((expPartition_parameter_continuous Ly Z hZ).comp (continuous_fst.prodMk continuous_snd.fst))
  intro w
  exact ne_of_gt (expPartition_pos Ly hLy (Z w.1)
    (hZ.comp (continuous_const.prodMk continuous_id)) w.2.1)
end
end LSV
