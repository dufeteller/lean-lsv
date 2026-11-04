import LSV.CalibratedFluxConvergence

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The elementary Hellinger bound is proved, including either zero value. -/
theorem sqrt_difference_square_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a-Real.sqrt b)^2 ≤ |a-b| := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have hh := mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
    nlinarith
  · have hba : b ≤ a := le_of_not_ge hab
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hh := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))
    nlinarith

theorem sqrt_memLp_two (f : Ω → ℝ) (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply hf.congr
  exact hf0.mono (fun x hx => (Real.sq_sqrt hx).symm)

/-- Real Cauchy--Schwarz with finite second moments. -/
theorem real_L2_integral_product_bound (f g : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x*g x| ∂μ) ≤ Real.sqrt (∫ x, (f x)^2 ∂μ)*Real.sqrt (∫ x, (g x)^2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← abs_mul,← Real.sqrt_eq_rpow] using hh

theorem sqrt_difference_integral_bound (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (∫ x, (Real.sqrt (f x)-Real.sqrt (g x))^2 ∂μ) ≤ ∫ x, |f x-g x| ∂μ := by
  have hm : MemLp (fun x => Real.sqrt (f x)-Real.sqrt (g x)) 2 μ :=
    (sqrt_memLp_two f hf hf0).sub (sqrt_memLp_two g hg hg0)
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  apply integral_mono_ae hi (hf.sub hg).abs
  filter_upwards [hf0,hg0] with x hx hy
  exact sqrt_difference_square_le (f x) (g x) hx hy

set_option maxHeartbeats 1000000 in
/-- Quantitative L1 bound for the product of two square roots. It uses
only the two L1 differences and masses, not a density lower bound or
pointwise convergence of the sequences. -/
theorem sqrt_product_L1_bound
    (f₁ g₁ f g : Ω → ℝ)
    (hf₁ : Integrable f₁ μ) (hg₁ : Integrable g₁ μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₁0 : ∀ᵐ x ∂μ, 0 ≤ f₁ x) (hg₁0 : ∀ᵐ x ∂μ, 0 ≤ g₁ x)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (∫ x, |Real.sqrt (f₁ x)*Real.sqrt (g₁ x)-Real.sqrt (f x)*Real.sqrt (g x)| ∂μ) ≤
      Real.sqrt (∫ x, |f₁ x-f x| ∂μ)*Real.sqrt (∫ x, g₁ x ∂μ)+
      Real.sqrt (∫ x, f x ∂μ)*Real.sqrt (∫ x, |g₁ x-g x| ∂μ) := by
  have hF₁ := sqrt_memLp_two f₁ hf₁ hf₁0
  have hG₁ := sqrt_memLp_two g₁ hg₁ hg₁0
  have hF := sqrt_memLp_two f hf hf0
  have hG := sqrt_memLp_two g hg hg0
  have hdf : MemLp (fun x => Real.sqrt (f₁ x)-Real.sqrt (f x)) 2 μ := hF₁.sub hF
  have hdg : MemLp (fun x => Real.sqrt (g₁ x)-Real.sqrt (g x)) 2 μ := hG₁.sub hG
  have hi1 : Integrable (fun x => (Real.sqrt (f₁ x)-Real.sqrt (f x))*Real.sqrt (g₁ x)) μ := hdf.integrable_mul hG₁
  have hi2 : Integrable (fun x => Real.sqrt (f x)*(Real.sqrt (g₁ x)-Real.sqrt (g x))) μ := hF.integrable_mul hdg
  have hiD : Integrable (fun x => Real.sqrt (f₁ x)*Real.sqrt (g₁ x)-Real.sqrt (f x)*Real.sqrt (g x)) μ :=
    (hF₁.integrable_mul hG₁).sub (hF.integrable_mul hG)
  have htri : (∫ x, |Real.sqrt (f₁ x)*Real.sqrt (g₁ x)-Real.sqrt (f x)*Real.sqrt (g x)| ∂μ) ≤
      (∫ x, |(Real.sqrt (f₁ x)-Real.sqrt (f x))*Real.sqrt (g₁ x)| ∂μ)+
      (∫ x, |Real.sqrt (f x)*(Real.sqrt (g₁ x)-Real.sqrt (g x))| ∂μ) := by
    rw [← integral_add hi1.abs hi2.abs]
    apply integral_mono hiD.abs (hi1.abs.add hi2.abs)
    intro x
    have he : Real.sqrt (f₁ x)*Real.sqrt (g₁ x)-Real.sqrt (f x)*Real.sqrt (g x) =
        (Real.sqrt (f₁ x)-Real.sqrt (f x))*Real.sqrt (g₁ x)+Real.sqrt (f x)*(Real.sqrt (g₁ x)-Real.sqrt (g x)) := by ring
    change |Real.sqrt (f₁ x)*Real.sqrt (g₁ x)-Real.sqrt (f x)*Real.sqrt (g x)| ≤
      |(Real.sqrt (f₁ x)-Real.sqrt (f x))*Real.sqrt (g₁ x)|+
      |Real.sqrt (f x)*(Real.sqrt (g₁ x)-Real.sqrt (g x))|
    rw [he]
    exact abs_add_le _ _
  have hC1 := real_L2_integral_product_bound _ _ hdf hG₁
  have hC2 := real_L2_integral_product_bound _ _ hF hdg
  have hGsq : (∫ x, (Real.sqrt (g₁ x))^2 ∂μ) = ∫ x, g₁ x ∂μ := integral_congr_ae (hg₁0.mono (fun x hx => Real.sq_sqrt hx))
  have hFsq : (∫ x, (Real.sqrt (f x))^2 ∂μ) = ∫ x, f x ∂μ := integral_congr_ae (hf0.mono (fun x hx => Real.sq_sqrt hx))
  rw [hGsq] at hC1
  rw [hFsq] at hC2
  have h1 := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (sqrt_difference_integral_bound f₁ f hf₁ hf hf₁0 hf0)) (Real.sqrt_nonneg (∫ x, g₁ x ∂μ))
  have h2 := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sqrt_difference_integral_bound g₁ g hg₁ hg hg₁0 hg0)) (Real.sqrt_nonneg (∫ x, f x ∂μ))
  exact htri.trans (add_le_add (hC1.trans h1) (hC2.trans h2))

/-- The mixed square-root density converges strongly in L1 for the ENTIRE
sequence. Both nonlinear square roots and all product integrabilities are
conclusions, requiring only the original two nonnegative L1 convergences. -/
theorem sqrt_product_L1_tendsto
    (fn gn : ℕ → Ω → ℝ) (f g : Ω → ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hgn : ∀ n, Integrable (gn n) μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ fn n x) (hgn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ gn n x)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hft : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0))
    (hgt : Tendsto (fun n => ∫ x, |gn n x-g x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => Real.sqrt (f x)*Real.sqrt (g x)) μ ∧
      (∀ n, Integrable (fun x => Real.sqrt (fn n x)*Real.sqrt (gn n x)) μ) ∧
      Tendsto (fun n => ∫ x, |Real.sqrt (fn n x)*Real.sqrt (gn n x)-
        Real.sqrt (f x)*Real.sqrt (g x)| ∂μ) atTop (𝓝 0) := by
  refine ⟨(sqrt_memLp_two f hf hf0).integrable_mul (sqrt_memLp_two g hg hg0),
    (fun n => (sqrt_memLp_two (fn n) (hfn n) (hfn0 n)).integrable_mul (sqrt_memLp_two (gn n) (hgn n) (hgn0 n))),?_⟩
  have hmass : Tendsto (fun n => ∫ x, gn n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    have hh := l1_test_integral_tendsto gn g (fun _ => (1 : ℝ)) 1 hgn hg
      aestronglyMeasurable_const zero_le_one (ae_of_all _ (fun _ => by norm_num)) hgt
    simpa only [mul_one] using hh
  have ht1 := ((Real.continuous_sqrt.tendsto 0).comp hft).mul
    ((Real.continuous_sqrt.tendsto (∫ x, g x ∂μ)).comp hmass)
  have ht2 := ((Real.continuous_sqrt.tendsto 0).comp hgt).const_mul (Real.sqrt (∫ x, f x ∂μ))
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _))
    (fun n => sqrt_product_L1_bound (fn n) (gn n) f g (hfn n) (hgn n) hf hg
      (hfn0 n) (hgn0 n) hf0 hg0)
  simpa only [Function.comp_def,Pi.add_apply,Pi.mul_apply,Real.sqrt_zero,zero_mul,mul_zero,add_zero] using ht1.add ht2
end
end LSV
