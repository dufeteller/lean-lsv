import LSV.ContinuousCoefficientSampling

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem continuous_cylinder_bound (T Lx Ly : ℝ) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly), |F w| ≤ K := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (hF.continuousOn : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
  exact ⟨|B|,abs_nonneg _,fun w hw => (hB w hw).trans (le_abs_self B)⟩

/-- A coefficient bounded only on the true cylinder is sufficient, because
the actual density is zero outside the time window. -/
theorem supported_cylinder_product_bound (T Lx Ly K : ℝ) (hK : 0 ≤ K)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F)
    (hbound : ∀ w ∈ Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly), |F w| ≤ K)
    (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)))
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)), w.1 ∉ Ioc 0 T → p w=0) :
    Integrable (fun w => F w*p w) ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)) ∧
    (∫ w, |F w*p w| ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) ≤
      K*(∫ w, |p w| ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) := by
  have hz : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)),
      w.2 ∈ Icc 0 Lx ×ˢ Icc 0 Ly := Measure.quasiMeasurePreserving_snd.ae (rectangleMeasure_ae_mem Lx Ly)
  have hb : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)), |F w*p w| ≤ K*|p w| := by
    filter_upwards [hz,hsupp] with w hz hs
    by_cases ht : w.1 ∈ Ioc 0 T
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound w ⟨⟨ht.1.le,ht.2⟩,hz⟩) (abs_nonneg _)
    · rw [hs ht]
      simp
  have hdom := hp.abs.const_mul K
  have hi : Integrable (fun w => F w*p w) ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)) :=
    hdom.mono' (hF.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi.abs hdom hb
  rwa [integral_const_mul] at hh

/-- Strong convergence of the actual densities implies strong convergence
of their continuously weighted products on the same cylinder. -/
theorem continuous_cylinder_products_L1 (T Lx Ly : ℝ)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F)
    (pn : ℕ → ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hpn : ∀ n, Integrable (pn n) ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)))
    (hp : Integrable p ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)))
    (hsn : ∀ n, ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)), w.1 ∉ Ioc 0 T → pn n w=0)
    (hsp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)), w.1 ∉ Ioc 0 T → p w=0)
    (hL1 : Tendsto (fun n => ∫ w, |pn n w-p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) atTop (𝓝 0)) :
    Integrable (fun w => F w*p w) ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)) ∧
    (∀ n, Integrable (fun w => F w*pn n w) ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) ∧
    Tendsto (fun n => ∫ w, |F w*pn n w-F w*p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := continuous_cylinder_bound T Lx Ly F hF
  have hprod := supported_cylinder_product_bound T Lx Ly K hK F hF hbound
  refine ⟨(hprod p hp hsp).1,fun n => (hprod (pn n) (hpn n) (hsn n)).1,?_⟩
  have hb (n : ℕ) : (∫ w, |F w*pn n w-F w*p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) ≤
      K*(∫ w, |pn n w-p w| ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) := by
    have hs : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)),
        w.1 ∉ Ioc 0 T → pn n w-p w=0 := by
      filter_upwards [hsn n,hsp] with w hn hp
      intro ht
      rw [hn ht,hp ht,sub_self]
    have hh := (hprod (fun w => pn n w-p w) ((hpn n).sub hp) hs).2
    simpa only [mul_sub] using hh
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) hb
  simpa only [mul_zero] using hL1.const_mul K
end
end LSV
