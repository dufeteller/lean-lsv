import LSV.ScalarDistributionMollifier
import LSV.ScalarResolventTestEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Spatial smoothing of a weighted law. The original law may be singular. -/
def scalarMeasureConvolution (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, K (x-y)*f y ∂(μ : Measure ℝ)

theorem scalarMeasureConvolution_slice_integrable
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : Continuous K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) (x : ℝ) :
    Integrable (fun y => K (x-y)*f y) (μ : Measure ℝ) := by
  obtain ⟨C,hC⟩ := hK.bounded_above_of_compact_support hc
  apply (integrable_const (C*A)).mono'
    (((hK.comp (continuous_const.sub continuous_id)).measurable.mul hf).aestronglyMeasurable)
  exact ae_of_all _ (fun y => by
    change ‖K (x-y)*f y‖ ≤ C*A
    rw [norm_mul,Real.norm_eq_abs (f y)]
    exact mul_le_mul (hC _) (hb y) (abs_nonneg _) ((norm_nonneg (K 0)).trans (hC 0)))

/-- Differentiation under the law integral uses only a bound on the weight;
no density and no moment of the law is required. -/
theorem scalarMeasureConvolution_hasDerivAt
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) (x : ℝ) :
    HasDerivAt (scalarMeasureConvolution μ K f)
      (scalarMeasureConvolution μ (deriv K) f x) x := by
  have hd : ContDiff ℝ ∞ (deriv K) := hK.deriv'
  obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hc.deriv
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => K (x-y)*f y) (F' := fun x y => deriv K (x-y)*f y)
    (μ := (μ : Measure ℝ)) (bound := fun _ => C*A) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (fun u =>
      (((hK.continuous.comp (continuous_const.sub continuous_id)).measurable.mul hf).aestronglyMeasurable)))
    (scalarMeasureConvolution_slice_integrable μ K f hK.continuous hc hf A hb x)
    (((hd.continuous.comp (continuous_const.sub continuous_id)).measurable.mul hf).aestronglyMeasurable)
    (ae_of_all _ (fun y u _ => by
      rw [norm_mul,Real.norm_eq_abs (f y)]
      exact mul_le_mul (hC _) (hb y) (abs_nonneg _) ((norm_nonneg (deriv K 0)).trans (hC 0))))
    (integrable_const (C*A)) ?_).2
  exact ae_of_all _ (fun y u _ => by
    simpa only [Function.comp_def,mul_one,id_eq] using!
      (((hK.differentiable (by simp) (u-y)).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const y)).mul_const (f y)))

theorem scalarMeasureConvolution_smooth
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) :
    ContDiff ℝ ∞ (scalarMeasureConvolution μ K f) := by
  have hh (n : ℕ) : ∀ K : ℝ → ℝ, ContDiff ℝ ∞ K → HasCompactSupport K →
      ContDiff ℝ n (scalarMeasureConvolution μ K f) := by
    induction n with
    | zero =>
      intro J hJ hj
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x =>
        (scalarMeasureConvolution_hasDerivAt μ J f hJ hj hf A hb x).continuousAt))
    | succ n ih =>
      intro J hJ hj
      rw [show ((n+1:ℕ):ℕ∞ω)=(n:ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv]
      refine ⟨fun x => (scalarMeasureConvolution_hasDerivAt μ J f hJ hj hf A hb x).differentiableAt,by simp,?_⟩
      rw [show deriv (scalarMeasureConvolution μ J f)=scalarMeasureConvolution μ (deriv J) f from
        funext (fun x => (scalarMeasureConvolution_hasDerivAt μ J f hJ hj hf A hb x).deriv)]
      exact ih _ hJ.deriv' hj.deriv
  exact contDiff_infty.mpr (fun n => hh n K hK hc)

/-- Fubini gives the exact spatial mass of the weighted smoothing. -/
theorem scalarMeasureConvolution_integrable_mass
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : Continuous K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) :
    Integrable (scalarMeasureConvolution μ K f) ∧
    (∫ x, scalarMeasureConvolution μ K f x)=(∫ x,K x)*(∫ y,f y ∂(μ : Measure ℝ)) := by
  have hKi : Integrable K volume := hK.integrable_of_hasCompactSupport hc
  have hfi : Integrable f (μ : Measure ℝ) :=
    (integrable_const A).mono' hf.aestronglyMeasurable (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hb))
  let F := fun z : ℝ × ℝ => K (z.2-z.1)*f z.1
  have hFm : StronglyMeasurable F :=
    (((hK.comp (continuous_snd.sub continuous_fst)).measurable).mul (hf.comp measurable_fst)).stronglyMeasurable
  have hFi : Integrable F ((μ : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => (hKi.comp_sub_right y).mul_const (f y)),?_⟩
    have he : (fun y => ∫ x,‖F (y,x)‖)=fun y => (∫ x,‖K x‖)*‖f y‖ := by
      funext y
      simp only [F,norm_mul]
      rw [integral_mul_const,integral_sub_right_eq_self (fun x => ‖K x‖) y]
    rw [he]
    exact hfi.norm.const_mul _
  refine ⟨hFi.integral_prod_right,?_⟩
  calc
    _ = ∫ y,(∫ x,K (x-y)*f y) ∂(μ : Measure ℝ) := (integral_integral_swap hFi).symm
    _ = _ := by simp_rw [integral_mul_const,integral_sub_right_eq_self]; rw [integral_const_mul]

/-- Concrete positive smoothing of a probability, using the existing compact
approximate identity. -/
def scalarMollifiedLaw (n : ℕ) (μ : ProbabilityMeasure ℝ) : ℝ → ℝ :=
  scalarMeasureConvolution μ (entropyScalarKernel n) (fun _ => 1)

def scalarMollifiedLawFlux (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) : ℝ → ℝ :=
  scalarMeasureConvolution μ (entropyScalarKernel n) a

theorem scalarMollifiedLaw_smooth (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    ContDiff ℝ ∞ (scalarMollifiedLaw n μ) :=
  scalarMeasureConvolution_smooth μ _ _ (entropyScalarKernel_smooth n) (entropyScalarKernel_compact n)
    measurable_const 1 (fun _ => by norm_num)

theorem scalarMollifiedLaw_nonnegative (n : ℕ) (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    0≤scalarMollifiedLaw n μ x := integral_nonneg (fun y => by
  exact mul_nonneg (entropyScalarKernel_nonnegative n (x-y)) zero_le_one)

theorem scalarMollifiedLaw_integrable_mass (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    Integrable (scalarMollifiedLaw n μ) ∧ (∫ x,scalarMollifiedLaw n μ x)=1 := by
  have hh := scalarMeasureConvolution_integrable_mass μ _ (fun _ => 1)
    (entropyScalarKernel_smooth n).continuous (entropyScalarKernel_compact n)
    measurable_const 1 (fun _ => by norm_num)
  have hm : (∫ x,entropyScalarKernel n x)=1 := (entropyScalarBump n).integral_normed
  simpa [scalarMollifiedLaw,hm] using hh

/-- Ellipticity survives smoothing as an ORDER relation for the flux, without
commutators, density assumptions, or differentiating the original coefficient. -/
theorem scalarMollifiedLawFlux_sandwich
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (amin amax : ℝ) (hmin : 0≤amin) (hb : ∀ y,amin≤a y ∧ a y≤amax) (x : ℝ) :
    amin*scalarMollifiedLaw n μ x≤scalarMollifiedLawFlux n μ a x ∧
    scalarMollifiedLawFlux n μ a x≤amax*scalarMollifiedLaw n μ x := by
  have hab (y : ℝ) : |a y|≤amax := by rw [abs_of_nonneg (hmin.trans (hb y).1)]; exact (hb y).2
  have hi := scalarMeasureConvolution_slice_integrable μ _ a (entropyScalarKernel_smooth n).continuous
    (entropyScalarKernel_compact n) ha amax hab x
  have hik := scalarMeasureConvolution_slice_integrable μ _ (fun _ => 1)
    (entropyScalarKernel_smooth n).continuous (entropyScalarKernel_compact n)
    measurable_const 1 (fun _ => by norm_num) x
  simp only [mul_one] at hik
  change amin*(∫ y,entropyScalarKernel n (x-y)*1 ∂(μ : Measure ℝ))≤_ ∧
    _≤amax*(∫ y,entropyScalarKernel n (x-y)*1 ∂(μ : Measure ℝ))
  simp only [mul_one]
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · exact integral_mono (hik.const_mul amin) hi (fun y => by
      simpa only [mul_comm amin] using mul_le_mul_of_nonneg_left (hb y).1 (entropyScalarKernel_nonnegative n _))
  · exact integral_mono hi (hik.const_mul amax) (fun y => by
      simpa only [mul_comm amax] using mul_le_mul_of_nonneg_left (hb y).2 (entropyScalarKernel_nonnegative n _))

theorem scalarMeasureConvolution_joint_measurable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (K : ℝ → ℝ) (hK : Measurable K) (a : ℝ × ℝ → ℝ) (ha : Measurable a) :
    Measurable (fun z : ℝ × ℝ => scalarMeasureConvolution (q z.1) K (fun y => a (z.1,y)) z.2) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => K (z.1.2-z.2)*a (z.1.1,z.2)) :=
    (hK.comp (measurable_fst.snd.sub measurable_snd)).mul
      (ha.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := narrowContinuousKernel (fun z : ℝ × ℝ => q z.1) (hq.comp continuous_fst))).measurable

theorem scalarMollifiedLaw_joint_measurable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2) :=
  scalarMeasureConvolution_joint_measurable q hq _ (entropyScalarKernel_smooth n).continuous.measurable
    (fun _ => 1) measurable_const

theorem scalarMollifiedLaw_uniform_bound (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (μ : ProbabilityMeasure ℝ) (x : ℝ), scalarMollifiedLaw n μ x≤C := by
  obtain ⟨C,hC⟩ := (entropyScalarKernel_smooth n).continuous.bounded_above_of_compact_support
    (entropyScalarKernel_compact n)
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro μ x
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure ℝ))
    (f := fun y => entropyScalarKernel n (x-y)*1) (ae_of_all _ (fun y => by
      simpa only [mul_one] using hC (x-y)))
  exact (le_abs_self _).trans (by simpa [scalarMollifiedLaw,scalarMeasureConvolution] using h)

theorem scalarMollifiedLawFlux_deriv
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (A : ℝ) (hb : ∀ y,|a y|≤A) (x : ℝ) :
    deriv (scalarMollifiedLawFlux n μ a) x=
      scalarMeasureConvolution μ (deriv (entropyScalarKernel n)) a x :=
  (scalarMeasureConvolution_hasDerivAt μ _ a (entropyScalarKernel_smooth n)
    (entropyScalarKernel_compact n) ha A hb x).deriv

theorem scalarMollifiedLawFlux_second_deriv
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (A : ℝ) (hb : ∀ y,|a y|≤A) (x : ℝ) :
    deriv (deriv (scalarMollifiedLawFlux n μ a)) x=
      scalarMeasureConvolution μ (deriv (deriv (entropyScalarKernel n))) a x := by
  rw [show deriv (scalarMollifiedLawFlux n μ a)=scalarMeasureConvolution μ (deriv (entropyScalarKernel n)) a
    from funext (scalarMollifiedLawFlux_deriv n μ a ha A hb)]
  exact (scalarMeasureConvolution_hasDerivAt μ _ a (entropyScalarKernel_smooth n).deriv'
    (entropyScalarKernel_compact n).deriv ha A hb x).deriv

theorem entropyReflectedTest_second_derivative (n : ℕ) (x y : ℝ) :
    deriv (deriv (entropyReflectedTest n x : ℝ → ℝ)) y=
      deriv (deriv (entropyScalarKernel n)) (x-y) := by
  rw [show deriv (entropyReflectedTest n x : ℝ → ℝ)=(fun y => -deriv (entropyScalarKernel n) (x-y))
    from funext (entropyReflectedTest_derivative n x)]
  have hd : ContDiff ℝ ∞ (deriv (entropyScalarKernel n)) := (entropyScalarKernel_smooth n).deriv'
  simpa only [Function.comp_def,mul_neg,mul_one,sub_zero,zero_sub,neg_neg,id_eq] using!
    (((hd.differentiable (by simp) (x-y)).hasDerivAt.comp y
      ((hasDerivAt_const y x).sub (hasDerivAt_id y))).neg).deriv

/-- The smoothed equation is derived by actual compact tests. Both spatial
flux derivatives are the derivatives of the same explicit convolution. -/
theorem scalarMollifiedLaw_evolution
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T A : ℝ) (hb : ∀ t∈Icc 0 T,∀ x,|a (t,x)|≤A)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 T,(∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (n : ℕ) (x : ℝ) (t : ℝ) (ht : t∈Icc 0 T) :
    scalarMollifiedLaw n (q t) x=scalarMollifiedLaw n (q 0) x+
      ∫ s in 0..t,(deriv (deriv (scalarMollifiedLawFlux n (q s) (fun y => a (s,y)))) x+
        deriv (scalarMollifiedLawFlux n (q s) (fun y => a (s,y))) x)/2 := by
  have hh := heq (entropyReflectedTest n x) (entropyReflectedTest n x).property.1
    (entropyReflectedTest n x).property.2 t ht
  change (∫ y,entropyScalarKernel n (x-y) ∂(q t : Measure ℝ)) = _ at hh
  change (∫ y,entropyScalarKernel n (x-y)*1 ∂(q t : Measure ℝ))=_
  simp only [mul_one]
  rw [hh]
  apply congrArg₂ (· + ·)
  · simp only [scalarMollifiedLaw,scalarMeasureConvolution,entropyReflectedTest,mul_one]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  exact ae_of_all _ (fun s hs => by
    have hsT : s∈Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    have ham : Measurable (fun y => a (s,y)) := ha.comp (measurable_const.prodMk measurable_id)
    rw [scalarMollifiedLawFlux_second_deriv n (q s) _ ham A (hb s hsT),
      scalarMollifiedLawFlux_deriv n (q s) _ ham A (hb s hsT)]
    have hd : ContDiff ℝ ∞ (deriv (entropyScalarKernel n)) := (entropyScalarKernel_smooth n).deriv'
    have hdd : ContDiff ℝ ∞ (deriv (deriv (entropyScalarKernel n))) := hd.deriv'
    have h1 := scalarMeasureConvolution_slice_integrable (q s) (deriv (entropyScalarKernel n))
      (fun y => a (s,y)) hd.continuous
      (entropyScalarKernel_compact n).deriv ham A (hb s hsT) x
    have h2 := scalarMeasureConvolution_slice_integrable (q s) (deriv (deriv (entropyScalarKernel n)))
      (fun y => a (s,y)) hdd.continuous
      (entropyScalarKernel_compact n).deriv.deriv ham A (hb s hsT) x
    unfold scalarMeasureConvolution
    rw [← integral_add h2 h1,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by
      dsimp only
      simp only [entropyReflectedTest_second_derivative,entropyReflectedTest_derivative]
      ring))

end
end LSV
