import LSV.LocalCoefficientStrongConvergence

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The growth bound extends from the centred cell to the entire periodic
lift. It is the actual spatial derivative that is periodic. -/
theorem originalDiffusionApproximation_global_derivative_growth
    (T A : ℝ) (hA : 0 < A) (η D : ℝ × ℝ → ℝ) (hm : Measurable η) (hDm : Measurable D)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T}, |D z| ≤ C*Real.exp (e*z.2^2))
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun y => η (t,y)) (fun y => D (t,y))) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y,
      |deriv (fun s => originalDiffusionApproximation T A n η (t,s)) y| ≤ C*Real.exp (e*y^2) := by
  have hb := (originalDiffusionApproximation_derivative_properties T A hA η D hm hDm hη hgD hsec).1
  intro e he
  obtain ⟨C,hC,hbound⟩ := hb e he
  refine ⟨C,hC,?_⟩
  intro n t y
  let f := originalDiffusionApproximation T A n η
  have hs : ContDiff ℝ ∞ f := periodicFactorDiffusion_smooth n _
    (extendedFactorDiffusion_measurable T A η hm) A hA.le (extendedFactorDiffusion_bounds T A hA η hη)
  have hslice : ContDiff ℝ ∞ (fun s => f (t,s)) := hs.comp (contDiff_const.prodMk contDiff_id)
  have hp := derivative_periodic (fun s => f (t,s)) (deriv (fun s => f (t,s))) _
    (periodicFactorDiffusion_periodic n _ A t)
    (fun s => (hslice.differentiable (by simp) s).hasDerivAt)
  obtain ⟨s,hsr,hsy,heq⟩ := periodic_value_centered _ (driftTorusRadius_pos n) _ hp y
  change |deriv (fun s => f (t,s)) y| ≤ C*Real.exp (e*y^2)
  rw [heq]
  apply (hbound n t s hsr).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ he.le
  nlinarith [sq_abs s,sq_abs y,abs_nonneg s,abs_nonneg y]

/-- Each fixed periodic diffusion is uniformly positive on its entire
lift. The lower bound depends on n, exactly as permitted in the book. -/
theorem originalDiffusionApproximation_fixed_positive_lower_bound
    (T A : ℝ) (hA : 0 < A) (η : ℝ × ℝ → ℝ) (hm : Measurable η)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A)
    (hinv : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ y, |(η (t,y))⁻¹| ≤ C*Real.exp (e*y^2)) :
    ∀ n, ∃ c : ℝ, 0 < c ∧ ∀ t y, c ≤ originalDiffusionApproximation T A n η (t,y) := by
  obtain ⟨_,hp,hpos,hinvb,_⟩ := originalDiffusionApproximation_properties T A hA η hm hη hinv
  obtain ⟨C,hC,hbound⟩ := hinvb 1 (by norm_num)
  intro n
  let B := C*Real.exp ((driftTorusRadius n)^2)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨1/B,by positivity,?_⟩
  intro t y
  obtain ⟨s,hs,-,heq⟩ := periodic_value_centered _ (driftTorusRadius_pos n) _ (hp n t) y
  rw [heq]
  apply (one_div_le hB (hpos n (t,s)).1).mpr
  have hb : (originalDiffusionApproximation T A n η (t,s))⁻¹ ≤ B := by
    apply (hbound n t s).trans
    dsimp [B]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hR := driftTorusRadius_pos n
    nlinarith [sq_abs s,abs_nonneg s]
  simpa only [one_div] using hb

/-- Strong local convergence of the values uses only the original value
and inverse bounds. It does not assume a joint limiting LSV density. -/
theorem originalDiffusionApproximation_local_L1 (T A : ℝ) (hA : 0 < A)
    (η : ℝ × ℝ → ℝ) (hm : Measurable η)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A)
    (hinv : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ y, |(η (t,y))⁻¹| ≤ C*Real.exp (e*y^2))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKT : K ⊆ {z : ℝ × ℝ | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K, |originalDiffusionApproximation T A n η z-η z|) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨hs,_,hb,_,ht⟩ := originalDiffusionApproximation_properties T A hA η hm hη hinv
  have ht' := (ae_restrict_iff' (measurableSet_Icc.preimage measurable_fst)).mp ht
  apply bounded_coefficients_ae_tendsto_L1 (volume.restrict K) _ η
    (fun n => (hs n).continuous.aestronglyMeasurable) hm.aestronglyMeasurable A A
  · exact fun n => ae_of_all _ (fun z => by
      rw [abs_of_pos (hb n z).1]
      exact (hb n z).2)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have h := hη z.1 (hKT hz) z.2
    simpa only [abs_of_pos h.1] using h.2
  · filter_upwards [ht'.filter_mono ae_restrict_le,ae_restrict_mem hK.measurableSet] with z hz hzk
    exact hz (hKT hzk)

theorem originalDiffusionApproximation_derivative_local_L1
    (T A : ℝ) (hA : 0 < A) (η D : ℝ × ℝ → ℝ) (hm : Measurable η) (hDm : Measurable D)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T}, |D z| ≤ C*Real.exp (e*z.2^2))
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun y => η (t,y)) (fun y => D (t,y)))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKT : K ⊆ {z : ℝ × ℝ | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K,
      |deriv (fun s => originalDiffusionApproximation T A n η (z.1,s)) z.2-D z|) atTop (𝓝 0) := by
  let fn := fun n => originalDiffusionApproximation T A n η
  have hs (n : ℕ) : ContDiff ℝ ∞ (fn n) := periodicFactorDiffusion_smooth n _
    (extendedFactorDiffusion_measurable T A η hm) A hA.le (extendedFactorDiffusion_bounds T A hA η hη)
  have hd (n : ℕ) (z : ℝ × ℝ) : deriv (fun s => fn n (z.1,s)) z.2=partialY (fn n) z :=
    (smooth_slice_derivative_y _ (hs n) z.1 z.2).deriv
  obtain ⟨C,hC,hbound⟩ := originalDiffusionApproximation_global_derivative_growth
    T A hA η D hm hDm hη hgD hsec 1 (by norm_num)
  obtain ⟨B,hB,hD⟩ := hgD 1 (by norm_num)
  have hD' := (ae_restrict_iff' (measurableSet_Icc.preimage measurable_fst)).mp hD
  have ht := (originalDiffusionApproximation_derivative_properties T A hA η D hm hDm hη hgD hsec).2
  have ht' := (ae_restrict_iff' (measurableSet_Icc.preimage measurable_fst)).mp ht
  have hmajor : Continuous (fun z : ℝ × ℝ => (C+B)*Real.exp (z.2^2)) := by fun_prop
  have h := tendsto_integral_of_dominated_convergence (μ:=volume.restrict K) (f:=fun _ => (0:ℝ))
    (F:=fun n z => |deriv (fun s => fn n (z.1,s)) z.2-D z|)
    (fun z => (C+B)*Real.exp (z.2^2))
    (fun n => by
      have hm' := (smooth_partialY _ (hs n)).continuous.aestronglyMeasurable (μ:=volume.restrict K)
      have hm'' := (hm'.sub hDm.aestronglyMeasurable).norm
      simpa only [← hd,Real.norm_eq_abs,Pi.sub_apply] using hm'')
    (hmajor.locallyIntegrable.integrableOn_isCompact hK)
    (fun n => by
      filter_upwards [hD'.filter_mono ae_restrict_le,ae_restrict_mem hK.measurableSet] with z hz hzk
      have hh := (abs_sub (deriv (fun s => fn n (z.1,s)) z.2) (D z)).trans
        (add_le_add (hbound n z.1 z.2) (hz (hKT hzk)))
      simpa only [Real.norm_eq_abs,abs_abs,one_mul,add_mul] using hh)
    (by
      filter_upwards [ht'.filter_mono ae_restrict_le,ae_restrict_mem hK.measurableSet] with z hz hzk
      simpa only [sub_self,abs_zero] using ((hz (hKT hzk)).sub_const (D z)).abs)
  simpa only [integral_zero] using h

end
end LSV
