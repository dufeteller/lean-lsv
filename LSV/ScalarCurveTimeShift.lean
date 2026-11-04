import LSV.ScalarWholeLineUniqueness
import LSV.ScalarFrozenBackwardEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarTimeShiftCoefficient (a : ℝ × ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  a (r+z.1,z.2)

def scalarTimeShiftCurve (q : ℝ → ProbabilityMeasure ℝ) (r : ℝ) (t : ℝ) : ProbabilityMeasure ℝ :=
  q (r+t)

@[simp] theorem scalarTimeShiftCurve_zero (q : ℝ → ProbabilityMeasure ℝ) (r : ℝ) :
    scalarTimeShiftCurve q r 0=q r := by simp only [scalarTimeShiftCurve,add_zero]

theorem scalarTimeShiftCoefficient_measurable (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r : ℝ) :
    Measurable (scalarTimeShiftCoefficient a r) :=
  ha.comp ((measurable_fst.const_add r).prodMk measurable_snd)

theorem scalarTimeShiftCurve_continuous (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (r : ℝ) :
    Continuous (scalarTimeShiftCurve q r) := hq.comp (continuous_const.add continuous_id)

theorem scalarTimeShiftCoefficient_bounds (a : ℝ × ℝ → ℝ) (T r lo hi : ℝ)
    (hr : r∈Icc 0 T) (hb : ∀t∈Icc 0 T,∀x,lo≤a (t,x) ∧ a (t,x)≤hi) :
    ∀t∈Icc 0 (T-r),∀x,lo≤scalarTimeShiftCoefficient a r (t,x) ∧
      scalarTimeShiftCoefficient a r (t,x)≤hi := by
  intro t ht x
  exact hb (r+t) ⟨by linarith [hr.1,ht.1],by linarith [ht.2]⟩ x

theorem scalarTimeShiftCoefficient_lipschitz (a : ℝ × ℝ → ℝ) (T r : ℝ) (K : ℝ≥0)
    (hr : r∈Icc 0 T) (hK : ∀t∈Icc 0 T,LipschitzWith K (fun x=>a (t,x))) :
    ∀t∈Icc 0 (T-r),LipschitzWith K (fun x=>scalarTimeShiftCoefficient a r (t,x)) := by
  intro t ht
  exact hK (r+t) ⟨by linarith [hr.1,ht.1],by linarith [ht.2]⟩

/-- The increment equation is deduced from the equation based at zero.
Integrability follows from bounded coefficients and probability mass. -/
theorem scalar_compact_equation_increment
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T B : ℝ) (hB : 0≤B)
    (hb : ∀s∈Icc 0 T,∀x,|a (s,x)|≤B)
    (heq : ∀f : ℝ→ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀t∈Icc 0 T,
      (∫x,f x ∂(q t : Measure ℝ))=(∫x,f x ∂(q 0 : Measure ℝ))+
        ∫s in 0..t,∫x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (r t : ℝ) (hr : r∈Icc 0 T) (ht : t∈Icc 0 T) :
    (∫x,f x ∂(q t : Measure ℝ))=(∫x,f x ∂(q r : Measure ℝ))+
      ∫s in r..t,∫x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ) := by
  let g := fun s=>∫x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ)
  have hg : IntegrableOn g (Icc 0 T) := scalar_generator_pairing_integrable q hq a ha T B hB hb f hf hk
  have hgi (u : ℝ) (hu : u∈Icc 0 T) : IntervalIntegrable g volume 0 u := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hu.1]
    exact hg.mono_set (Icc_subset_Icc le_rfl hu.2)
  have hdiff := intervalIntegral.integral_interval_sub_left (hgi t ht) (hgi r hr)
  have her := heq f hf hk r hr
  have het := heq f hf hk t ht
  change (∫x,f x ∂(q t : Measure ℝ))=(∫x,f x ∂(q r : Measure ℝ))+(∫s in r..t,g s)
  change (∫x,f x ∂(q r : Measure ℝ))=(∫x,f x ∂(q 0 : Measure ℝ))+(∫s in 0..r,g s) at her
  change (∫x,f x ∂(q t : Measure ℝ))=(∫x,f x ∂(q 0 : Measure ℝ))+(∫s in 0..t,g s) at het
  linarith

/-- Restarting the actual Fokker--Planck curve at r preserves its integrated
compact-test equation on [0,T-r]. No increment equation is assumed. -/
theorem scalar_compact_equation_timeShift
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T B : ℝ) (hB : 0≤B)
    (hb : ∀s∈Icc 0 T,∀x,|a (s,x)|≤B)
    (heq : ∀f : ℝ→ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀t∈Icc 0 T,
      (∫x,f x ∂(q t : Measure ℝ))=(∫x,f x ∂(q 0 : Measure ℝ))+
        ∫s in 0..t,∫x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (r : ℝ) (hr : r∈Icc 0 T) :
    ∀f : ℝ→ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀t∈Icc 0 (T-r),
      (∫x,f x ∂(scalarTimeShiftCurve q r t : Measure ℝ))=
        (∫x,f x ∂(scalarTimeShiftCurve q r 0 : Measure ℝ))+
        ∫s in 0..t,∫x,scalarTimeShiftCoefficient a r (s,x)/2*
          (deriv (deriv f) x-deriv f x) ∂(scalarTimeShiftCurve q r s : Measure ℝ) := by
  intro f hf hk t ht
  have hrt : r+t∈Icc 0 T := ⟨by linarith [hr.1,ht.1],by linarith [ht.2]⟩
  have he := scalar_compact_equation_increment q hq a ha T B hB hb heq f hf hk r (r+t) hr hrt
  simp only [scalarTimeShiftCurve,scalarTimeShiftCoefficient,add_zero]
  rw [intervalIntegral.integral_comp_add_left
    (fun s=>∫x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ)) r]
  simpa only [add_zero] using he

/-- The full score-derived density class also survives restarting. Its upper
bound only improves because r+t is at least t. -/
theorem scalar_score_density_curve_timeShift
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (T B : ℝ)
    (ha : Measurable a) (hB : 0≤B) (hb : ∀s∈Icc 0 T,∀x,|a (s,x)|≤B)
    (hqD : HasScalarScoreDensityCurve q a T) (r : ℝ) (hr : r∈Icc 0 T) :
    HasScalarScoreDensityCurve (scalarTimeShiftCurve q r) (scalarTimeShiftCoefficient a r) (T-r) := by
  obtain ⟨hq,p,hp,hp0,C,hC,hslice,heq⟩ := hqD
  refine ⟨scalarTimeShiftCurve_continuous q hq r,scalarTimeShiftCoefficient p r,
    scalarTimeShiftCoefficient_measurable p hp r,fun z=>hp0 (r+z.1,z.2),C,hC,?_,
    scalar_compact_equation_timeShift q hq a ha T B hB hb heq r hr⟩
  intro t ht
  have hrt : r+t∈Ioc 0 T := ⟨by linarith [hr.1,ht.1],by linarith [ht.2]⟩
  obtain ⟨hd,hi,hm,hbound⟩ := hslice (r+t) hrt
  refine ⟨hd,hi,hm,?_⟩
  have hpow : (1/(r+t))^((1:ℝ)/2)≤(1/t)^((1:ℝ)/2) :=
    Real.rpow_le_rpow (div_nonneg zero_le_one hrt.1.le) (one_div_le_one_div_of_le ht.1 (by linarith [hr.1])) (by norm_num)
  filter_upwards [hbound] with x hx
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) hC.le))

/-- Exact translation of the integrated frozen variance; it does not require
time continuity or even an integrability premise. -/
theorem scalarFrozenVariance_timeShift (a : ℝ × ℝ → ℝ) (r s t y : ℝ) :
    scalarFrozenVariance (scalarTimeShiftCoefficient a r) s t y=
      scalarFrozenVariance a (r+s) (r+t) y :=
  intervalIntegral.integral_comp_add_left (fun u=>a (u,y)) r

theorem scalarFrozenGaussian_timeShift (a : ℝ × ℝ → ℝ) (r s t x y : ℝ) :
    scalarFrozenGaussian (scalarTimeShiftCoefficient a r) s t x y=
      scalarFrozenGaussian a (r+s) (r+t) x y := by
  simp only [scalarFrozenGaussian,scalarFrozenVariance_timeShift]

theorem scalarTerminalFrozenGaussian_timeShift (a : ℝ × ℝ → ℝ) (r s t x y : ℝ) :
    scalarTerminalFrozenGaussian (scalarTimeShiftCoefficient a r) s t x y=
      scalarTerminalFrozenGaussian a (r+s) (r+t) x y := by
  simp only [scalarTerminalFrozenGaussian,scalarFrozenVariance_timeShift]

theorem scalarTerminalDefect_timeShift (a : ℝ × ℝ → ℝ) (r s t x y : ℝ) :
    scalarTerminalDefect (scalarTimeShiftCoefficient a r) s t x y=
      scalarTerminalDefect a (r+s) (r+t) x y := by
  simp only [scalarTerminalDefect,scalarFrozenVariance_timeShift,scalarTimeShiftCoefficient]

end
end LSV
