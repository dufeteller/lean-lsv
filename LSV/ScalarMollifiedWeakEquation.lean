import LSV.ScalarMollifiedProbability

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section

theorem entropyScalarMollify_smooth (n : ℕ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (entropyScalarMollify n φ) :=
  hk.contDiff_convolution_right (lsmul ℝ ℝ)
    ((entropyScalarBump n).integrable_normed (μ := volume)).locallyIntegrable hφ

theorem entropyScalarMollify_compact (n : ℕ) (φ : ℝ → ℝ) (hk : HasCompactSupport φ) :
    HasCompactSupport (entropyScalarMollify n φ) :=
  HasCompactSupport.convolution (lsmul ℝ ℝ) (entropyScalarKernel_compact n) hk

theorem entropyScalarMollify_test_deriv (n : ℕ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    deriv (entropyScalarMollify n φ)=entropyScalarMollify n (deriv φ) := by
  funext x
  exact (hk.hasDerivAt_convolution_right (lsmul ℝ ℝ)
    ((entropyScalarBump n).integrable_normed (μ := volume)).locallyIntegrable
      (hφ.of_le (by simp)) x).deriv

theorem entropyScalarMollify_test_second_deriv (n : ℕ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    deriv (deriv (entropyScalarMollify n φ))=entropyScalarMollify n (deriv (deriv φ)) := by
  rw [entropyScalarMollify_test_deriv n φ hφ hk]
  exact entropyScalarMollify_test_deriv n _ hφ.deriv' hk.deriv

theorem entropyScalarMollify_reflected (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    entropyScalarMollify n φ x=∫ y,entropyScalarKernel n (y-x)*φ y := by
  change (∫ y,entropyScalarKernel n y*φ (x-y))=_
  rw [← integral_sub_left_eq_self (fun y => entropyScalarKernel n y*φ (x-y)) volume x]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    dsimp only
    rw [sub_sub_cancel]
    congr 1
    have he := (entropyScalarBump n).normed_neg (μ := volume) (y-x)
    simpa only [neg_sub,entropyScalarKernel] using he)

/-- Fubini for the weighted smoothing. The multiplier is merely bounded
Borel; differentiating it is never required. -/
theorem scalarMeasureConvolution_test_duality
    (μ : ProbabilityMeasure ℝ) (K f φ : ℝ → ℝ)
    (hK : Continuous K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y,|f y|≤A)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x,scalarMeasureConvolution μ K f x*φ x)=
      ∫ y,f y*(∫ x,K (x-y)*φ x) ∂(μ : Measure ℝ) := by
  obtain ⟨C,hC⟩ := hK.bounded_above_of_compact_support hc
  have hC0 := (norm_nonneg (K 0)).trans (hC 0)
  have hA0 := (abs_nonneg (f 0)).trans (hb 0)
  have hφi : Integrable φ volume := hφ.integrable_of_hasCompactSupport hk
  let F := fun z : ℝ × ℝ => K (z.1-z.2)*f z.2*φ z.1
  have hm : Measurable F :=
    (((hK.comp (continuous_fst.sub continuous_snd)).measurable.mul (hf.comp measurable_snd)).mul
      (hφ.measurable.comp measurable_fst))
  have hi : Integrable F (volume.prod (μ : Measure ℝ)) := by
    apply ((hφi.norm.const_mul (C*A)).comp_fst (μ : Measure ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      change ‖K (z.1-z.2)*f z.2*φ z.1‖≤C*A*‖φ z.1‖
      rw [norm_mul,norm_mul,Real.norm_eq_abs (f z.2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hC _) (hb _) (abs_nonneg _) hC0) (norm_nonneg _))
  calc
    _ = ∫ x,∫ y,K (x-y)*f y*φ x ∂(μ : Measure ℝ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => (integral_mul_const (φ x) _).symm)
    _ = ∫ y,(∫ x,K (x-y)*f y*φ x) ∂(μ : Measure ℝ) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring))

theorem scalarMollifiedLawFlux_test_duality
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a φ : ℝ → ℝ)
    (ha : Measurable a) (A : ℝ) (hb : ∀ y,|a y|≤A)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x,scalarMollifiedLawFlux n μ a x*φ x)=
      ∫ y,a y*entropyScalarMollify n φ y ∂(μ : Measure ℝ) := by
  rw [scalarMollifiedLawFlux,scalarMeasureConvolution_test_duality μ _ a φ
    (entropyScalarKernel_smooth n).continuous (entropyScalarKernel_compact n) ha A hb hφ hk]
  simp_rw [entropyScalarMollify_reflected]

theorem scalarMollifiedLaw_test_duality
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x,scalarMollifiedLaw n μ x*φ x)=
      ∫ y,entropyScalarMollify n φ y ∂(μ : Measure ℝ) := by
  have hh := scalarMollifiedLawFlux_test_duality n μ (fun _ => 1) φ measurable_const 1
    (fun _ => by norm_num) hφ hk
  simpa [scalarMollifiedLaw,scalarMollifiedLawFlux] using hh

theorem entropyScalarMollify_sub_compact (n : ℕ) (φ ψ : ℝ → ℝ)
    (hφ : Continuous φ) (hkφ : HasCompactSupport φ)
    (hψ : Continuous ψ) (hkψ : HasCompactSupport ψ) :
    entropyScalarMollify n (fun x => φ x-ψ x)=
      fun x => entropyScalarMollify n φ x-entropyScalarMollify n ψ x := by
  funext x
  simp_rw [entropyScalarMollify_reflected,mul_sub]
  obtain ⟨C,hC⟩ := (entropyScalarKernel_smooth n).continuous.bounded_above_of_compact_support
    (entropyScalarKernel_compact n)
  have hi (f : ℝ → ℝ) (hf : Continuous f) (hk : HasCompactSupport f) :
      Integrable (fun y => entropyScalarKernel n (y-x)*f y) :=
    (hf.integrable_of_hasCompactSupport hk).bdd_mul
      ((entropyScalarKernel_smooth n).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ (fun y => hC (y-x)))
  exact integral_sub (hi φ hφ hkφ) (hi ψ hψ hkψ)

/-- The smoothed density has the exact weak Fokker--Planck equation with
its smoothed flux. This follows from the original measure equation, without
assuming a density or an energy estimate for that original law. -/
theorem scalarMollifiedLaw_weak_equation
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T A : ℝ) (hb : ∀ t∈Icc 0 T,∀ x,|a (t,x)|≤A)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 T,(∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (n : ℕ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (t : ℝ) (ht : t∈Icc 0 T) :
    (∫ x,scalarMollifiedLaw n (q t) x*φ x)=(∫ x,scalarMollifiedLaw n (q 0) x*φ x)+
      ∫ s in 0..t,∫ x,scalarMollifiedLawFlux n (q s) (fun y => a (s,y)) x/2*
        (deriv (deriv φ) x-deriv φ x) := by
  rw [scalarMollifiedLaw_test_duality n (q t) φ hφ.continuous hk,
    scalarMollifiedLaw_test_duality n (q 0) φ hφ.continuous hk,
    heq _ (entropyScalarMollify_smooth n φ hφ hk) (entropyScalarMollify_compact n φ hk) t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  exact ae_of_all _ (fun s hs => by
    have ham : Measurable (fun y => a (s,y)) := ha.comp (measurable_const.prodMk measurable_id)
    have hsT : s∈Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
    have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
    rw [entropyScalarMollify_test_second_deriv n φ hφ hk,entropyScalarMollify_test_deriv n φ hφ hk]
    have hl := entropyScalarMollify_sub_compact n (deriv (deriv φ)) (deriv φ)
      hdd.continuous hk.deriv.deriv hd.continuous hk.deriv
    have hh := scalarMollifiedLawFlux_test_duality n (q s) (fun y => a (s,y))
      (fun x => deriv (deriv φ) x-deriv φ x) ham A (hb s hsT)
      (hdd.continuous.sub hd.continuous) (hk.deriv.deriv.sub hk.deriv)
    rw [hl] at hh
    calc
      _ = (∫ y,a (s,y)*(entropyScalarMollify n (deriv (deriv φ)) y-
          entropyScalarMollify n (deriv φ) y) ∂(q s : Measure ℝ))/2 := by
        rw [← integral_div]
        apply integral_congr_ae
        exact ae_of_all _ (fun y => by ring)
      _ = (∫ x,scalarMollifiedLawFlux n (q s) (fun y => a (s,y)) x*
          (deriv (deriv φ) x-deriv φ x))/2 := by rw [hh]
      _ = _ := by
        rw [← integral_div]
        apply integral_congr_ae
        exact ae_of_all _ (fun y => by ring))

end
end LSV
