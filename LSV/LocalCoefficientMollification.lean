import LSV.FactorDiffusionApproximation
import LSV.WeakMollification
import LSV.CoefficientGrowthRepresentatives

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- Differentiation of convolution needs only local integrability because
the kernel and its derivative are compactly supported. -/
theorem lsvMollify_local_derivative_kernel (n : ℕ) (p : ℝ × ℝ → ℝ)
    (hp : LocallyIntegrable p volume) (z v : ℝ × ℝ) :
    fderiv ℝ (lsvMollify n p) z v = ∫ u, p u*fderiv ℝ (lsvKernel n) (z-u) v := by
  have hd := (lsvKernel_compact n).hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hp ((lsvKernel_smooth n).of_le (by simp : (1:ℕ∞) ≤ ∞)) z
  have hks : ContDiff ℝ ∞ (fderiv ℝ (lsvKernel n)) := (lsvKernel_smooth n).fderiv_right (by simp)
  have hi := ((lsvKernel_compact n).fderiv ℝ).convolutionExists_right
    ((lsmul ℝ ℝ).precompR (ℝ × ℝ)) hp hks.continuous z
  rw [lsvMollify_eq_right,hd.fderiv,convolution_def,integral_apply hi]
  rfl

/-- Commutation for the coefficients of the book: global L1 integrability
is not imposed on either the coefficient or its weak derivative. -/
theorem weak_derivative_local_mollify (p D : ℝ × ℝ → ℝ)
    (hp : LocallyIntegrable p volume) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ u, D u*φ u) =
      -(∫ u, p u*smoothTestDerivative v φ u)) (n : ℕ) (z : ℝ × ℝ) :
    fderiv ℝ (lsvMollify n p) z v=lsvMollify n D z := by
  have hh := hweak (reflectedKernelTest n z)
  simp only [reflectedKernelTest_derivative,mul_neg,integral_neg,neg_neg] at hh
  rw [lsvMollify_local_derivative_kernel n p hp z v,← hh,lsvMollify_eq_right,convolution_def]
  rfl

theorem lsvMollify_uniform_factor_growth (f : ℝ × ℝ → ℝ)
    (hm : Measurable f) (hg : FactorSubGaussianGrowth f) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y,
      |lsvMollify n f (t,y)| ≤ C*Real.exp (e*y^2) := by
  have hh := mollifiedFactorDrift_uniform_growth coefficientKernelMeasure f
    (fun _ _ => 1) hm (fun _ => measurable_const) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
    coefficientKernelMeasure_factor_support hg
  simpa only [mollifiedFactorDrift_kernel_eq,one_mul] using hh

theorem lsvMollify_local_ae_tendsto (f : ℝ × ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => lsvMollify n f z) atTop (𝓝 (f z)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=lsvMollifierBump) (K:=2) ?_ ?_ hf
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall (fun n => by
      change 1/((n:ℝ)+1) ≤ 2*(1/(2*((n:ℝ)+1)))
      have hn : (n:ℝ)+1≠0 := by positivity
      field_simp
      norm_num)

/-- A uniform derivative envelope derived from the original weak
derivative, rather than from derivatives of the shrinking kernel. -/
theorem lsvMollify_uniform_weak_derivative_growth (f D : ℝ × ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (hD : Measurable D) (hgD : FactorSubGaussianGrowth D)
    (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ u, D u*φ u) =
      -(∫ u, f u*smoothTestDerivative v φ u)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y,
      |fderiv ℝ (lsvMollify n f) (t,y) v| ≤ C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := lsvMollify_uniform_factor_growth D hD hgD e he
  refine ⟨C,hC,?_⟩
  intro n t y
  rw [weak_derivative_local_mollify f D hf v hweak]
  exact hbound n t y

theorem coefficientFactorCutoff_scaled (n : ℕ) (y : ℝ) :
    coefficientFactorCutoff n y=coefficientFactorCutoff 0 (y/((n:ℝ)+1)) := by
  rw [(coefficientFactorCutoff n).apply,(coefficientFactorCutoff 0).apply]
  simp only [coefficientFactorCutoff,Nat.cast_zero,zero_add,mul_one,div_one,inv_one,
    sub_zero,smul_eq_mul,one_mul]
  have hn : (n:ℝ)+1≠0 := by positivity
  rw [mul_div_cancel_right₀ 2 hn]
  congr 1
  rw [div_eq_mul_inv,mul_comm]

theorem coefficientFactorCutoff_derivative (n : ℕ) (y : ℝ) :
    deriv (coefficientFactorCutoff n) y=
      deriv (coefficientFactorCutoff 0) (y/((n:ℝ)+1))/((n:ℝ)+1) := by
  have he : (coefficientFactorCutoff n : ℝ → ℝ)=
      (fun y => coefficientFactorCutoff 0 (y/((n:ℝ)+1))) := funext (coefficientFactorCutoff_scaled n)
  rw [he]
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff 0) := (coefficientFactorCutoff 0).contDiff
  have hb := (hs.differentiable (by simp) (y/((n:ℝ)+1))).hasDerivAt
  have hd := hb.comp y ((hasDerivAt_id y).div_const ((n:ℝ)+1))
  simpa only [Function.comp_def,id_eq,one_div,div_eq_mul_inv,one_mul] using hd.deriv

theorem coefficientFactorCutoff_uniform_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, |deriv (coefficientFactorCutoff n) y| ≤ C := by
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff 0) := (coefficientFactorCutoff 0).contDiff
  have hc := hs.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := ((coefficientFactorCutoff 0).hasCompactSupport.deriv).exists_bound_of_continuous hc
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro n y
  rw [coefficientFactorCutoff_derivative,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  have hh : |deriv (coefficientFactorCutoff 0) (y/((n:ℝ)+1))| ≤ max B 0 :=
    (hB _).trans (le_max_left _ _)
  have hn : 1 ≤ (n:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) n; linarith
  exact hh.trans (le_mul_of_one_le_right (le_max_right _ _) hn)

/-- The derivative formula holds also at the endpoints of the centred
cell, since the periodization agrees on an open neighbourhood. -/
theorem periodicFactorDiffusion_derivative (n : ℕ) (η D : ℝ × ℝ → ℝ)
    (hm : Measurable η) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A)
    (hweak : ∀ φ : smoothCompactTests, (∫ u, D u*φ u) =
      -(∫ u, η u*smoothTestDerivative (0,1) φ u))
    (t y : ℝ) (hy : |y| ≤ driftTorusRadius n) :
    deriv (fun s => periodicFactorDiffusion n η A (t,s)) y=
      deriv (coefficientFactorCutoff n) y*(lsvMollify n η (t,y)-A)+
      coefficientFactorCutoff n y*lsvMollify n D (t,y) := by
  have hi := factorGrowth_locallyIntegrable η hm (bounded_positive_factor_growth η A hA hη)
  have hs : ContDiff ℝ ∞ (lsvMollify n η) :=
    (lsvKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ) (lsvKernel_smooth n) hi
  have hds := (hs.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
  have hds' : HasDerivAt (fun s => lsvMollify n η (t,s)) (lsvMollify n D (t,y)) y := by
    simpa only [Function.comp_def,id_eq,weak_derivative_local_mollify η D hi (0,1) hweak] using hds
  have hc : ContDiff ℝ ∞ (coefficientFactorCutoff n) := (coefficientFactorCutoff n).contDiff
  have hχ := (hc.differentiable (by simp) y).hasDerivAt
  have hlocal := factorPeriodization_eventuallyEq (2*driftTorusRadius n) (2*((n:ℝ)+1))
    (by have := driftTorusRadius_pos n; positivity) (factorDiffusionPerturbation n η A)
    (factorDiffusionPerturbation_zero n η A) (t,y) (by unfold driftTorusRadius at *; linarith)
  have hslice : (fun s => periodicFactorDiffusion n η A (t,s)) =ᶠ[𝓝 y]
      (fun s => A+coefficientFactorCutoff n s*(lsvMollify n η (t,s)-A)) := by
    have htend : Tendsto (fun s : ℝ => (t,s)) (𝓝 y) (𝓝 (t,y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hlocal.comp_tendsto htend] with s h
    simp only [Function.comp_apply] at h
    change A+factorPeriodization _ _ (t,s)=A+factorDiffusionPerturbation n η A (t,s)
    rw [h]
  rw [hslice.deriv_eq]
  simpa only [Pi.mul_apply,mul_comm,mul_left_comm] using ((hχ.mul (hds'.sub_const A)).const_add A).deriv

theorem periodicFactorDiffusion_uniform_derivative_growth (η D : ℝ × ℝ → ℝ)
    (hm : Measurable η) (hD : Measurable D) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) (hgD : FactorSubGaussianGrowth D)
    (hweak : ∀ φ : smoothCompactTests, (∫ u, D u*φ u) =
      -(∫ u, η u*smoothTestDerivative (0,1) φ u)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      |deriv (fun s => periodicFactorDiffusion n η A (t,s)) y| ≤ C*Real.exp (e*y^2) := by
  intro e he
  obtain ⟨Cχ,hCχ,hχ⟩ := coefficientFactorCutoff_uniform_derivative_bound
  obtain ⟨CD,hCD,hD_bound⟩ := lsvMollify_uniform_factor_growth D hD hgD e he
  refine ⟨Cχ*A+CD,by positivity,?_⟩
  intro n t y hy
  rw [periodicFactorDiffusion_derivative n η D hm A hA hη hweak t y hy]
  have hmoll := lsvMollify_positive_factor_bounds n η hm A hA hη t y
  have hdiff : |lsvMollify n η (t,y)-A| ≤ A := by
    rw [abs_of_nonpos (by linarith : lsvMollify n η (t,y)-A ≤ 0)]
    linarith
  have hc : |coefficientFactorCutoff n y| ≤ 1 := by
    rw [abs_of_nonneg (coefficientFactorCutoff n).nonneg]
    exact (coefficientFactorCutoff n).le_one
  calc
    _ ≤ |deriv (coefficientFactorCutoff n) y| * |lsvMollify n η (t,y)-A|+
        |coefficientFactorCutoff n y| * |lsvMollify n D (t,y)| := by
      simpa only [abs_mul] using abs_add_le
        (deriv (coefficientFactorCutoff n) y*(lsvMollify n η (t,y)-A))
        (coefficientFactorCutoff n y*lsvMollify n D (t,y))
    _ ≤ Cχ*A+CD*Real.exp (e*y^2) := by
      apply add_le_add (mul_le_mul (hχ n y) hdiff (abs_nonneg _) hCχ)
      exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
        (by simpa only [one_mul] using hD_bound n t y)
    _ ≤ (Cχ*A+CD)*Real.exp (e*y^2) := by
      have hexp : 1 ≤ Real.exp (e*y^2) := Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg y))
      nlinarith [mul_nonneg hCχ hA]

theorem periodicFactorDiffusion_derivative_ae_tendsto (η D : ℝ × ℝ → ℝ)
    (hm : Measurable η) (hD : Measurable D) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A) (hgD : FactorSubGaussianGrowth D)
    (hweak : ∀ φ : smoothCompactTests, (∫ u, D u*φ u) =
      -(∫ u, η u*smoothTestDerivative (0,1) φ u)) :
    ∀ᵐ z ∂volume, Tendsto (fun n => deriv (fun s => periodicFactorDiffusion n η A (z.1,s)) z.2)
      atTop (𝓝 (D z)) := by
  filter_upwards [lsvMollify_local_ae_tendsto D (factorGrowth_locallyIntegrable D hD hgD)] with z hz
  apply hz.congr'
  have hn : ∀ᶠ n : ℕ in atTop, |z.2| ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z.2|)
  filter_upwards [hn] with n hn
  have hy : |z.2| ≤ driftTorusRadius n := by
    unfold driftTorusRadius
    have := Nat.cast_nonneg (α:=ℝ) n
    linarith
  rw [periodicFactorDiffusion_derivative n η D hm A hA hη hweak z.1 z.2 hy]
  have hball : z.2 ∈ Metric.ball 0 (coefficientFactorCutoff n).rIn := by
    simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff]
    linarith
  have hχlocal := (coefficientFactorCutoff n).eventuallyEq_one_of_mem_ball hball
  have hχ : coefficientFactorCutoff n z.2=1 := hχlocal.eq_of_nhds
  have hdχ : deriv (coefficientFactorCutoff n) z.2=0 := by
    simpa only [Pi.one_def,deriv_const] using hχlocal.deriv_eq
  simp only [hχ,hdχ,zero_mul,one_mul,zero_add]

/-- Almost-everywhere derivative growth suffices, as in (H2). The common
pointwise representative is constructed internally and the distributional
identity is transferred to it by equality almost everywhere. -/
theorem periodicFactorDiffusion_weak_derivative_estimates (η D : ℝ × ℝ → ℝ)
    (hm : Measurable η) (hD : Measurable D) (A : ℝ) (hA : 0 ≤ A)
    (hη : ∀ z, 0 < η z ∧ η z ≤ A)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z : ℝ × ℝ ∂volume, |D z| ≤ C*Real.exp (e*z.2^2))
    (hweak : ∀ φ : smoothCompactTests, (∫ u, D u*φ u) =
      -(∫ u, η u*smoothTestDerivative (0,1) φ u)) :
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      |deriv (fun s => periodicFactorDiffusion n η A (t,s)) y| ≤ C*Real.exp (e*y^2)) ∧
    (∀ᵐ z ∂volume, Tendsto (fun n => deriv (fun s => periodicFactorDiffusion n η A (z.1,s)) z.2)
      atTop (𝓝 (D z))) := by
  obtain ⟨D₀,hm₀,heq,hg₀⟩ := factor_derivative_growth_representative D hD hgD
  have hw₀ : ∀ φ : smoothCompactTests, (∫ u, D₀ u*φ u) =
      -(∫ u, η u*smoothTestDerivative (0,1) φ u) := by
    intro φ
    rw [← hweak φ]
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    rw [hz]
  refine ⟨periodicFactorDiffusion_uniform_derivative_growth η D₀ hm hm₀ A hA hη hg₀ hw₀,?_⟩
  filter_upwards [periodicFactorDiffusion_derivative_ae_tendsto η D₀ hm hm₀ A hA hη hg₀ hw₀,heq] with z hz heqz
  rwa [heqz] at hz

end
end LSV
