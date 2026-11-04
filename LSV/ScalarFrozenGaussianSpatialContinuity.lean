import LSV.ScalarFrozenSignedParametrix

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integration in Borel time preserves the spatial Lipschitz constant,
with the exact factor equal to the elapsed time. -/
theorem scalarFrozenVariance_lipschitz (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (s t lo hi : ℝ) (hst : s≤t)
    (hb : ∀u∈Icc s t,∀y,lo≤a (u,y) ∧ a (u,y)≤hi)
    (K : ℝ≥0) (hK : ∀u∈Icc s t,LipschitzWith K (fun y=>a (u,y))) :
    LipschitzWith (K*(Real.toNNReal (t-s))) (scalarFrozenVariance a s t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := scalarFrozenVariance_intervalIntegrable a ha s t x lo hi hst (fun u hu=>hb u hu x)
  have hy := scalarFrozenVariance_intervalIntegrable a ha s t y lo hi hst (fun u hu=>hb u hu y)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun u=>a (u,x)-a (u,y)) (a:=s) (b:=t) (C:=(K:ℝ)*|x-y|) (fun u hu=>by
      rw [uIoc_of_le hst] at hu
      simpa only [Real.norm_eq_abs,Real.dist_eq] using
        (hK u ⟨hu.1.le,hu.2⟩).norm_sub_le x y)
  rw [intervalIntegral.integral_sub hx hy] at hn
  simp only [Real.dist_eq,NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  convert hn using 1
  · rfl
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    ring

/-- Joint spatial continuity of the terminal-frozen kernel at fixed positive
elapsed time, derived from the original coefficient, not assumed of a kernel. -/
theorem scalarTerminalFrozenGaussian_continuous_spatial
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t lo hi : ℝ) (hst : s<t) (hlo : 0<lo)
    (hb : ∀u∈Icc s t,∀y,lo≤a (u,y) ∧ a (u,y)≤hi)
    (K : ℝ≥0) (hK : ∀u∈Icc s t,LipschitzWith K (fun y=>a (u,y))) :
    Continuous (fun w : ℝ × ℝ=>scalarTerminalFrozenGaussian a s t w.1 w.2) := by
  have hA : Continuous (fun w : ℝ × ℝ=>scalarFrozenVariance a s t w.2) :=
    (scalarFrozenVariance_lipschitz a ha s t lo hi hst.le hb K hK).continuous.comp continuous_snd
  have hpos (w : ℝ × ℝ) : 0<scalarFrozenVariance a s t w.2 :=
    scalarFrozenVariance_pos a ha s t w.2 lo hi hst hlo (fun u hu=>hb u hu w.2)
  have he : (fun w : ℝ × ℝ=>scalarTerminalFrozenGaussian a s t w.1 w.2)=
      fun w : ℝ × ℝ=>(Real.sqrt (2*Real.pi*scalarFrozenVariance a s t w.2))⁻¹*
        Real.exp (-(w.1-(w.2+scalarFrozenVariance a s t w.2/2))^2/
          (2*scalarFrozenVariance a s t w.2)) := by
    funext w
    simp only [scalarTerminalFrozenGaussian,gaussianPDFReal,Real.coe_toNNReal _ (hpos w).le]
  rw [he]
  apply Continuous.mul
  · exact ((continuous_const : Continuous (fun _ : ℝ × ℝ=>(2*Real.pi:ℝ))).mul hA).sqrt.inv₀ (fun w=>ne_of_gt (Real.sqrt_pos.mpr (by
      change 0<(2*Real.pi)*scalarFrozenVariance a s t w.2
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (hpos w))))
  · apply Real.continuous_exp.comp
    exact ((continuous_fst.sub (continuous_snd.add (hA.div_const 2))).pow 2).neg.div
      ((continuous_const : Continuous (fun _ : ℝ × ℝ=>(2:ℝ))).mul hA)
      (fun w=>ne_of_gt (mul_pos (by norm_num) (hpos w)))

/-- The true backward defect is jointly continuous in its two spatial endpoints.
No derivative in time of a, and no unproved property of a fundamental solution,
is used. -/
theorem scalarTerminalDefect_continuous_spatial
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t lo hi : ℝ) (hst : s<t) (hlo : 0<lo)
    (hb : ∀u∈Icc s t,∀y,lo≤a (u,y) ∧ a (u,y)≤hi)
    (K : ℝ≥0) (hK : ∀u∈Icc s t,LipschitzWith K (fun y=>a (u,y))) :
    Continuous (fun w : ℝ × ℝ=>scalarTerminalDefect a s t w.1 w.2) := by
  have hA : Continuous (fun w : ℝ × ℝ=>scalarFrozenVariance a s t w.2) :=
    (scalarFrozenVariance_lipschitz a ha s t lo hi hst.le hb K hK).continuous.comp continuous_snd
  have hpos (w : ℝ × ℝ) : 0<scalarFrozenVariance a s t w.2 :=
    scalarFrozenVariance_pos a ha s t w.2 lo hi hst hlo (fun u hu=>hb u hu w.2)
  have hG := scalarTerminalFrozenGaussian_continuous_spatial a ha s t lo hi hst hlo hb K hK
  have hc := (hK s ⟨le_rfl,hst.le⟩).continuous
  have hz := continuous_fst.sub (continuous_snd.add (hA.div_const 2))
  have hfirst : Continuous (fun w : ℝ × ℝ=>scalarGaussianFirst
      (w.2+scalarFrozenVariance a s t w.2/2) (scalarFrozenVariance a s t w.2) w.1) :=
    (hz.neg.div hA (fun w=>(hpos w).ne')).mul hG
  have hsecond : Continuous (fun w : ℝ × ℝ=>scalarGaussianSecond
      (w.2+scalarFrozenVariance a s t w.2/2) (scalarFrozenVariance a s t w.2) w.1) :=
    (((hz.pow 2).div (hA.pow 2) (fun w=>pow_ne_zero _ (hpos w).ne')).sub
      (continuous_const.div hA (fun w=>(hpos w).ne'))).mul hG
  exact (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).div_const 2).mul (hsecond.sub hfirst)

end
end LSV
