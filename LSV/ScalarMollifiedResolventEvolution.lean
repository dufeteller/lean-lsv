import LSV.ScalarMollifiedWeakEquation
import LSV.ScalarResolventPrimitive

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The effective coefficient of the smoothed equation, completed on zero
sets of the smoothed density. Its ellipticity will be proved from the original
bounds rather than imposed. -/
def scalarMollifiedVariance (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ)
    (amin x : ℝ) : ℝ :=
  if scalarMollifiedLaw n μ x=0 then amin else
    scalarMollifiedLawFlux n μ a x/scalarMollifiedLaw n μ x

theorem scalarMollifiedVariance_bounds
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (amin amax : ℝ) (hmin : 0≤amin) (hb : ∀ y,amin≤a y ∧ a y≤amax) (x : ℝ) :
    amin≤scalarMollifiedVariance n μ a amin x ∧ scalarMollifiedVariance n μ a amin x≤amax := by
  have hs := scalarMollifiedLawFlux_sandwich n μ a ha amin amax hmin hb x
  unfold scalarMollifiedVariance
  split_ifs with hz
  · exact ⟨le_rfl,(hb 0).1.trans (hb 0).2⟩
  · have hp : 0<scalarMollifiedLaw n μ x := lt_of_le_of_ne (scalarMollifiedLaw_nonnegative n μ x) (Ne.symm hz)
    exact ⟨(le_div_iff₀ hp).mpr hs.1,(div_le_iff₀ hp).mpr hs.2⟩

theorem scalarMollifiedVariance_flux
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (amin amax : ℝ) (hmin : 0≤amin) (hb : ∀ y,amin≤a y ∧ a y≤amax) (x : ℝ) :
    scalarMollifiedVariance n μ a amin x*scalarMollifiedLaw n μ x=scalarMollifiedLawFlux n μ a x := by
  have hs := scalarMollifiedLawFlux_sandwich n μ a ha amin amax hmin hb x
  unfold scalarMollifiedVariance
  split_ifs with hz
  · simp only [hz,mul_zero] at hs ⊢
    exact le_antisymm hs.1 hs.2
  · exact div_mul_cancel₀ _ hz

theorem scalarMollifiedVariance_joint_measurable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (n : ℕ) (amin : ℝ) :
    Measurable (fun z : ℝ × ℝ => scalarMollifiedVariance n (q z.1) (fun y => a (z.1,y)) amin z.2) := by
  have hp := scalarMollifiedLaw_joint_measurable q hq n
  have hg := scalarMeasureConvolution_joint_measurable q hq (entropyScalarKernel n)
    (entropyScalarKernel_smooth n).continuous.measurable a ha
  exact Measurable.ite (measurableSet_eq_fun hp measurable_const) measurable_const (hg.div hp)

/-- The probability curve obtained by smoothing really solves a scalar
Fokker--Planck equation with the bounded coefficient constructed above. -/
theorem scalarMollifiedProbability_weak_equation
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T amin amax : ℝ) (hmin : 0≤amin)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 T,(∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (n : ℕ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (t : ℝ) (ht : t∈Icc 0 T) :
    (∫ x,φ x ∂(scalarMollifiedProbability n (q t) : Measure ℝ))=
      (∫ x,φ x ∂(scalarMollifiedProbability n (q 0) : Measure ℝ))+
      ∫ s in 0..t,∫ x,scalarMollifiedVariance n (q s) (fun y => a (s,y)) amin x/2*
        (deriv (deriv φ) x-deriv φ x) ∂(scalarMollifiedProbability n (q s) : Measure ℝ) := by
  have hab (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : |a (s,x)|≤amax := by
    rw [abs_of_nonneg (hmin.trans (hb s hs x).1)]
    exact (hb s hs x).2
  have density_pair (s : ℝ) (f : ℝ → ℝ) :
      (∫ x,f x ∂(scalarMollifiedProbability n (q s) : Measure ℝ))=
        ∫ x,scalarMollifiedLaw n (q s) x*f x := by
    rw [← scalarMollifiedProbability_density,integral_withDensity_ofReal _ _
      (scalarMollifiedLaw_smooth n (q s)).continuous.measurable.aemeasurable
      (ae_of_all _ (scalarMollifiedLaw_nonnegative n (q s)))]
  rw [density_pair t φ,density_pair 0 φ,
    scalarMollifiedLaw_weak_equation q a ha T amax hab heq n φ hφ hk t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  exact ae_of_all _ (fun s hs => by
    rw [density_pair]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      dsimp only
      have hf := scalarMollifiedVariance_flux n (q s) (fun y => a (s,y))
        (ha.comp (measurable_const.prodMk measurable_id)) amin amax hmin
        (hb s ⟨hs.1.le,hs.2.trans ht.2⟩) x
      rw [← hf]
      ring))

/-- All hypotheses of the density-resolvent evolution are obtained for
fixed n from the measure equation alone. L2 here is an output of convolution,
not an assumption on q. -/
theorem scalarMollified_resolvent_evolution
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T amin amax : ℝ) (hT : 0≤T) (hmin : 0≤amin)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 T,(∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (n : ℕ) :
    HasScalarDensityResolventEvolution (fun t => scalarMollifiedProbability n (q t))
      (fun z => scalarMollifiedVariance n (q z.1) (fun y => a (z.1,y)) amin z.2)
      (fun z => scalarMollifiedLaw n (q z.1) z.2) T := by
  let Q := fun t => scalarMollifiedProbability n (q t)
  let p := fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2
  let c := fun z : ℝ × ℝ => scalarMollifiedVariance n (q z.1) (fun y => a (z.1,y)) amin z.2
  have hQ : Continuous Q := (scalarMollifiedProbability_continuous n).comp hq
  have hp : Measurable p := scalarMollifiedLaw_joint_measurable q hq n
  have hc : Measurable c := scalarMollifiedVariance_joint_measurable q hq a ha n amin
  have hmax : 0≤amax := hmin.trans ((hb 0 ⟨le_rfl,hT⟩ 0).1.trans (hb 0 ⟨le_rfl,hT⟩ 0).2)
  have hcb (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : |c (s,x)|≤amax := by
    have hh := scalarMollifiedVariance_bounds n (q s) (fun y => a (s,y))
      (ha.comp (measurable_const.prodMk measurable_id)) amin amax hmin (hb s hs) x
    rw [abs_of_nonneg (hmin.trans hh.1)]
    exact hh.2
  have htst := scalar_resolvent_temporal_tests Q hQ c hc T amax hT hmax hcb
    (scalarMollifiedProbability_weak_equation q a ha T amin amax hmin hb heq n)
  apply scalar_density_resolvent_evolution Q c p T hT hc hp
    (fun z => scalarMollifiedLaw_nonnegative n (q z.1) z.2)
    (fun s _ => scalarMollifiedProbability_density n (q s)) _ _ htst
  · intro s hs
    exact (scalarMollifiedLaw_integrable_mass n (q s)).1.bdd_mul
      (hc.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hcb s ⟨hs.1.le,hs.2⟩ x))
  · exact scalar_density_flux_memLp_two p c T amax (scalarMollifiedLaw_spacetime_memLp_two q hq T n)
      hc (fun s hs x => hcb s ⟨hs.1.le,hs.2⟩ x)

end
end LSV
