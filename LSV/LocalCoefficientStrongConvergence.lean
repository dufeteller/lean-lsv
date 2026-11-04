import LSV.OriginalLocalVarianceApproximation
import LSV.SmoothDivergence

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Finite-measure dominated convergence, exposing the boundedness and
measurability obligations needed for coefficient approximation. -/
theorem bounded_coefficients_ae_tendsto_L1 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fn : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (fn n) μ) (hfm : AEStronglyMeasurable f μ)
    (B C : ℝ) (hfn : ∀ n, ∀ᵐ z ∂μ, |fn n z| ≤ B) (hf : ∀ᵐ z ∂μ, |f z| ≤ C)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => fn n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => ∫ z, |fn n z-f z| ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=μ) (f:=fun _ => (0:ℝ))
    (fun _ => B+C) (fun n => ((hm n).sub hfm).norm) (integrable_const _)
    (fun n => by
      filter_upwards [hfn n,hf] with z hz hzf
      simpa only [Real.norm_eq_abs,abs_abs,Pi.sub_apply] using (abs_sub (fn n z) (f z)).trans (add_le_add hz hzf))
    (by
      filter_upwards [ht] with z hz
      simpa only [sub_self,abs_zero,Pi.sub_apply,Real.norm_eq_abs] using (hz.sub_const (f z)).abs)
  simpa only [Real.norm_eq_abs,integral_zero,Pi.sub_apply] using h

theorem joinedCoefficientApproximation_local_L1 (f : ℝ × ℝ → ℝ) (hm : Measurable f)
    (c B : ℝ) (hB : 0 ≤ B) (hc : |c| ≤ B) (hb : ∀ z, |f z| ≤ B)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    Tendsto (fun n => ∫ z in K, |joinedCoefficientApproximation n f c z-f z|) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hi := factorGrowth_locallyIntegrable f hm (bounded_factor_growth f B hB hb)
  apply bounded_coefficients_ae_tendsto_L1 (volume.restrict K) _ f
    (fun n => (joinedCoefficientApproximation_smooth n f c hi).continuous.aestronglyMeasurable)
    hm.aestronglyMeasurable B B
  · intro n
    exact ae_of_all _ (fun z => abs_le.mpr
      (joinedCoefficientApproximation_bounds n f hm (-B) B c (abs_le.mp hc)
        (fun z => abs_le.mp (hb z)) z.1 z.2))
  · exact ae_of_all _ hb
  · exact (joinedCoefficientApproximation_ae_tendsto f hi c).filter_mono ae_restrict_le

/-- Local L1 convergence for the two derivatives is part of the same
sequence, and is derived from the weak identities and common bounds. -/
theorem joinedCoefficientApproximation_two_derivatives_local_L1
    (f D DD : ℝ × ℝ → ℝ) (hm : Measurable f) (hDm : Measurable D) (hDDm : Measurable DD)
    (hw : HasWeakDirectionalDerivative f D (0,1))
    (hww : HasWeakDirectionalDerivative D DD (0,1))
    (c B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : ∀ z, |f z| ≤ B)
    (hD : ∀ᵐ z ∂volume, |D z| ≤ C) (hDD : ∀ᵐ z ∂volume, |DD z| ≤ C)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    Tendsto (fun n => ∫ z in K,
      |deriv (fun s => joinedCoefficientApproximation n f c (z.1,s)) z.2-D z|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z in K,
      |deriv (deriv (fun s => joinedCoefficientApproximation n f c (z.1,s))) z.2-DD z|) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let fn := fun n => joinedCoefficientApproximation n f c
  have hs (n : ℕ) : ContDiff ℝ ∞ (fn n) := joinedCoefficientApproximation_smooth n f c hw.1
  have hfirst (n : ℕ) (z : ℝ × ℝ) :
      deriv (fun s => fn n (z.1,s)) z.2=partialY (fn n) z :=
    (smooth_slice_derivative_y (fn n) (hs n) z.1 z.2).deriv
  have hsecond (n : ℕ) (z : ℝ × ℝ) :
      deriv (deriv (fun s => fn n (z.1,s))) z.2=partialY (partialY (fn n)) z := by
    have he : deriv (fun s => fn n (z.1,s))=(fun s => partialY (fn n) (z.1,s)) :=
      funext (fun s => hfirst n (z.1,s))
    rw [he]
    exact (smooth_slice_derivative_y _ (smooth_partialY _ (hs n)) z.1 z.2).deriv
  obtain ⟨C₀,-,hbd⟩ := joinedCoefficientApproximation_uniform_two_derivatives
    f D DD hm hDm hDDm hw hww c B C hB hC hb hD hDD
  have ht := (joinedCoefficientApproximation_two_derivatives_ae_tendsto f D DD hw hww c).filter_mono
    (ae_restrict_le (μ:=volume) (s:=K))
  have hmfirst (n : ℕ) : AEStronglyMeasurable
      (fun z : ℝ × ℝ => deriv (fun s => fn n (z.1,s)) z.2) (volume.restrict K) := by
    simp_rw [hfirst]
    exact (smooth_partialY _ (hs n)).continuous.aestronglyMeasurable
  have hmsecond (n : ℕ) : AEStronglyMeasurable
      (fun z : ℝ × ℝ => deriv (deriv (fun s => fn n (z.1,s))) z.2) (volume.restrict K) := by
    simp_rw [hsecond]
    exact (smooth_partialY _ (smooth_partialY _ (hs n))).continuous.aestronglyMeasurable
  have hbfirst (n : ℕ) : ∀ᵐ z ∂volume.restrict K,
      |deriv (fun s => fn n (z.1,s)) z.2| ≤ C₀ := ae_of_all _ (fun z => by
    have h : |deriv (fun s => fn n (z.1,s)) z.2|+
        |deriv (deriv (fun s => fn n (z.1,s))) z.2| ≤ C₀ := hbd n z.1 z.2
    linarith [abs_nonneg (deriv (deriv (fun s => fn n (z.1,s))) z.2)])
  have hbsecond (n : ℕ) : ∀ᵐ z ∂volume.restrict K,
      |deriv (deriv (fun s => fn n (z.1,s))) z.2| ≤ C₀ := ae_of_all _ (fun z => by
    have h : |deriv (fun s => fn n (z.1,s)) z.2|+
        |deriv (deriv (fun s => fn n (z.1,s))) z.2| ≤ C₀ := hbd n z.1 z.2
    linarith [abs_nonneg (deriv (fun s => fn n (z.1,s)) z.2)])
  exact ⟨bounded_coefficients_ae_tendsto_L1 (volume.restrict K) _ D hmfirst
    hDm.aestronglyMeasurable C₀ C hbfirst (hD.filter_mono ae_restrict_le) (ht.mono fun _ h => h.1),
    bounded_coefficients_ae_tendsto_L1 (volume.restrict K) _ DD hmsecond
    hDDm.aestronglyMeasurable C₀ C hbsecond (hDD.filter_mono ae_restrict_le) (ht.mono fun _ h => h.2)⟩

theorem originalLocalVarianceApproximation_local_L1 (T amin amax : ℝ)
    (hmin : 0 < amin) (hab : amin ≤ amax) (a : ℝ × ℝ → ℝ) (ham : Measurable a)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKT : K ⊆ {z : ℝ × ℝ | z.1 ∈ Icc 0 T}) :
    Tendsto (fun n => ∫ z in K, |originalLocalVarianceApproximation T amin n a z-a z|)
      atTop (𝓝 0) := by
  have hbound := local_variance_time_extension_bounds T amin amax hab a ha
  have h := joinedCoefficientApproximation_local_L1 (extendedFactorDiffusion T amin a)
    (extendedFactorDiffusion_measurable T amin a ham) amin amax (hmin.le.trans hab)
    (by rwa [abs_of_pos hmin]) (fun z => by
      rw [abs_of_pos (hmin.trans_le (hbound z).1)]
      exact (hbound z).2) K hK
  apply h.congr'
  apply Eventually.of_forall
  intro n
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have he : extendedFactorDiffusion T amin a z=a z := by
    have ht : z.1 ∈ Icc 0 T := hKT hz
    simp only [extendedFactorDiffusion,ite_eq_left ht]
  change |joinedCoefficientApproximation n (extendedFactorDiffusion T amin a) amin z -
    extendedFactorDiffusion T amin a z| =
    |joinedCoefficientApproximation n (extendedFactorDiffusion T amin a) amin z - a z|
  rw [he]

end
end LSV
