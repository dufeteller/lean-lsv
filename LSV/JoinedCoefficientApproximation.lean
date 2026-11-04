import LSV.BoundedCoefficientMollification

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- Smooth a coefficient, join it to a constant outside a growing core,
then periodize. The second coordinate may be price or factor. -/
def joinedCoefficientApproximation (n : ℕ) (f : ℝ × ℝ → ℝ) (c : ℝ) : ℝ × ℝ → ℝ :=
  periodicFactorDiffusion n f c

theorem joinedCoefficientApproximation_smooth (n : ℕ) (f : ℝ × ℝ → ℝ) (c : ℝ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (joinedCoefficientApproximation n f c) := by
  have hs : ContDiff ℝ ∞ (lsvMollify n f) :=
    (lsvKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ) (lsvKernel_smooth n) hf
  have hsp : ContDiff ℝ ∞ (factorDiffusionPerturbation n f c) :=
    ((coefficientFactorCutoff n).contDiff.comp contDiff_snd).mul (hs.sub contDiff_const)
  exact contDiff_const.add (factorPeriodization_smooth _ (2*((n:ℝ)+1))
    (by have := driftTorusRadius_pos n; positivity) _ hsp (factorDiffusionPerturbation_zero n f c))

theorem joinedCoefficientApproximation_periodic (n : ℕ) (f : ℝ × ℝ → ℝ) (c t : ℝ) :
    Function.Periodic (fun y => joinedCoefficientApproximation n f c (t,y))
      (2*driftTorusRadius n) := periodicFactorDiffusion_periodic n f c t

theorem joinedCoefficientApproximation_eventuallyEq (n : ℕ) (f : ℝ × ℝ → ℝ) (c t y : ℝ)
    (hy : |y| ≤ driftTorusRadius n) :
    (fun s => joinedCoefficientApproximation n f c (t,s)) =ᶠ[𝓝 y]
      (fun s => c+coefficientFactorCutoff n s*(lsvMollify n f (t,s)-c)) := by
  have hlocal := factorPeriodization_eventuallyEq (2*driftTorusRadius n) (2*((n:ℝ)+1))
    (by have := driftTorusRadius_pos n; positivity) (factorDiffusionPerturbation n f c)
    (factorDiffusionPerturbation_zero n f c) (t,y) (by unfold driftTorusRadius at *; linarith)
  have htend : Tendsto (fun s : ℝ => (t,s)) (𝓝 y) (𝓝 (t,y)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hlocal.comp_tendsto htend] with s h
  simp only [Function.comp_apply] at h
  change c+factorPeriodization _ _ (t,s)=c+factorDiffusionPerturbation n f c (t,s)
  rw [h]

theorem joinedCoefficientApproximation_bounds (n : ℕ) (f : ℝ × ℝ → ℝ)
    (hm : Measurable f) (l u c : ℝ) (hc : l ≤ c ∧ c ≤ u)
    (hf : ∀ z, l ≤ f z ∧ f z ≤ u) (t y : ℝ) :
    l ≤ joinedCoefficientApproximation n f c (t,y) ∧
      joinedCoefficientApproximation n f c (t,y) ≤ u := by
  obtain ⟨s,hs,-,heq⟩ := periodic_value_centered _ (driftTorusRadius_pos n)
    (fun y => joinedCoefficientApproximation n f c (t,y))
    (joinedCoefficientApproximation_periodic n f c t) y
  rw [heq,(joinedCoefficientApproximation_eventuallyEq n f c t s hs).eq_of_nhds]
  have hb := lsvMollify_interval_bounds n f hm l u hf (t,s)
  have hχ0 := (coefficientFactorCutoff n).nonneg (x:=s)
  have hχ1 := (coefficientFactorCutoff n).le_one (x:=s)
  constructor <;> nlinarith [mul_nonneg hχ0 (sub_nonneg.mpr hb.1),
    mul_nonneg hχ0 (sub_nonneg.mpr hb.2),
    mul_nonneg (sub_nonneg.mpr hχ1) (sub_nonneg.mpr hc.1),
    mul_nonneg (sub_nonneg.mpr hχ1) (sub_nonneg.mpr hc.2)]

theorem mollified_section_hasDerivAt (f D : ℝ × ℝ → ℝ)
    (hw : HasWeakDirectionalDerivative f D (0,1)) (n : ℕ) (t y : ℝ) :
    HasDerivAt (fun s => lsvMollify n f (t,s)) (lsvMollify n D (t,y)) y := by
  have hs : ContDiff ℝ ∞ (lsvMollify n f) :=
    (lsvKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ) (lsvKernel_smooth n) hw.1
  have hd := (hs.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
  simpa only [Function.comp_def,id_eq,weak_derivative_local_mollify f D hw.1 (0,1) hw.2.2] using hd

theorem joinedCoefficientApproximation_derivative (f D : ℝ × ℝ → ℝ)
    (hw : HasWeakDirectionalDerivative f D (0,1)) (n : ℕ) (c t y : ℝ)
    (hy : |y| ≤ driftTorusRadius n) :
    deriv (fun s => joinedCoefficientApproximation n f c (t,s)) y =
      deriv (coefficientFactorCutoff n) y*(lsvMollify n f (t,y)-c)+
        coefficientFactorCutoff n y*lsvMollify n D (t,y) := by
  rw [(joinedCoefficientApproximation_eventuallyEq n f c t y hy).deriv_eq]
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff n) := (coefficientFactorCutoff n).contDiff
  have hd := (((hs.differentiable (by simp) y).hasDerivAt).mul
    ((mollified_section_hasDerivAt f D hw n t y).sub_const c)).const_add c
  simpa only [Pi.mul_apply] using hd.deriv

theorem joinedCoefficientApproximation_second_derivative (f D DD : ℝ × ℝ → ℝ)
    (hw : HasWeakDirectionalDerivative f D (0,1))
    (hww : HasWeakDirectionalDerivative D DD (0,1)) (n : ℕ) (c t y : ℝ)
    (hy : |y| ≤ driftTorusRadius n) :
    deriv (deriv (fun s => joinedCoefficientApproximation n f c (t,s))) y =
      deriv (deriv (coefficientFactorCutoff n)) y*(lsvMollify n f (t,y)-c)+
        2*deriv (coefficientFactorCutoff n) y*lsvMollify n D (t,y)+
        coefficientFactorCutoff n y*lsvMollify n DD (t,y) := by
  rw [(joinedCoefficientApproximation_eventuallyEq n f c t y hy).deriv.deriv_eq]
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff n) := (coefficientFactorCutoff n).contDiff
  have hds : ContDiff ℝ ∞ (deriv (coefficientFactorCutoff n)) := hs.deriv'
  have he : deriv (fun s => c+coefficientFactorCutoff n s*(lsvMollify n f (t,s)-c)) =
      fun s => deriv (coefficientFactorCutoff n) s*(lsvMollify n f (t,s)-c)+
        coefficientFactorCutoff n s*lsvMollify n D (t,s) := by
    funext s
    simpa only [Pi.mul_apply] using ((((hs.differentiable (by simp) s).hasDerivAt).mul
      ((mollified_section_hasDerivAt f D hw n t s).sub_const c)).const_add c).deriv
  rw [he]
  have hd := (((hds.differentiable (by simp) y).hasDerivAt).mul
    ((mollified_section_hasDerivAt f D hw n t y).sub_const c)).add
    (((hs.differentiable (by simp) y).hasDerivAt).mul
      (mollified_section_hasDerivAt D DD hww n t y))
  convert hd.deriv using 1 <;> ring

theorem joinedCoefficientApproximation_ae_tendsto (f : ℝ × ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (c : ℝ) :
    ∀ᵐ z ∂volume, Tendsto (fun n => joinedCoefficientApproximation n f c z) atTop (𝓝 (f z)) := by
  filter_upwards [lsvMollify_local_ae_tendsto f hf] with z hz
  apply hz.congr'
  have hn : ∀ᶠ n : ℕ in atTop, |z.2| ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z.2|)
  filter_upwards [hn] with n hn
  have hy : |z.2| ≤ driftTorusRadius n := by
    unfold driftTorusRadius
    have := Nat.cast_nonneg (α:=ℝ) n
    linarith
  rw [(joinedCoefficientApproximation_eventuallyEq n f c z.1 z.2 hy).eq_of_nhds]
  have hχ : coefficientFactorCutoff n z.2=1 := by
    apply (coefficientFactorCutoff n).one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,coefficientFactorCutoff]
    linarith
  rw [hχ]
  ring

end
end LSV
