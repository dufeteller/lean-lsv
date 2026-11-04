import LSV.LocalCoefficientMollification

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Time, price and factor; no price variable is suppressed. -/
abbrev CoefficientSpace := ℝ × (ℝ × ℝ)

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
local instance : (volume : Measure CoefficientSpace).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))

def coefficientSpaceBump (n : ℕ) : ContDiffBump (0 : CoefficientSpace) where
  rIn := 1/(2*((n:ℝ)+1))
  rOut := 1/((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 2*((n:ℝ)+1)) (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

def coefficientSpaceKernel (n : ℕ) : CoefficientSpace → ℝ :=
  (coefficientSpaceBump n).normed volume

def coefficientSpaceMollify (n : ℕ) (f : CoefficientSpace → ℝ) : CoefficientSpace → ℝ :=
  coefficientSpaceKernel n ⋆[lsmul ℝ ℝ,volume] f

theorem coefficientSpaceKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (coefficientSpaceKernel n) :=
  (coefficientSpaceBump n).contDiff_normed

theorem coefficientSpaceKernel_compact (n : ℕ) : HasCompactSupport (coefficientSpaceKernel n) :=
  (coefficientSpaceBump n).hasCompactSupport_normed

theorem coefficientSpaceKernel_integrable (n : ℕ) : Integrable (coefficientSpaceKernel n) volume :=
  (coefficientSpaceBump n).integrable_normed

theorem coefficientSpaceKernel_nonneg (n : ℕ) (z : CoefficientSpace) :
    0 ≤ coefficientSpaceKernel n z := (coefficientSpaceBump n).nonneg_normed z

theorem coefficientSpaceKernel_mass (n : ℕ) : (∫ z, coefficientSpaceKernel n z)=1 :=
  (coefficientSpaceBump n).integral_normed

def coefficientSpaceKernelMeasure (n : ℕ) : Measure CoefficientSpace :=
  volume.withDensity (fun z => ENNReal.ofReal (coefficientSpaceKernel n z))

instance coefficientSpaceKernelMeasure_probability (n : ℕ) :
    IsProbabilityMeasure (coefficientSpaceKernelMeasure n) := by
  constructor
  rw [coefficientSpaceKernelMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (coefficientSpaceKernel_integrable n)
      (ae_of_all _ (coefficientSpaceKernel_nonneg n)),coefficientSpaceKernel_mass]
  norm_num

theorem coefficientSpaceKernelMeasure_support (n : ℕ) :
    ∀ᵐ u ∂coefficientSpaceKernelMeasure n, |u.2.2| ≤ 1 := by
  apply (ae_withDensity_iff ((coefficientSpaceKernel_smooth n).continuous.measurable.ennreal_ofReal)).mpr
  apply ae_of_all
  intro u hu
  have hk : u ∈ Function.support (coefficientSpaceKernel n) := by
    intro he
    exact hu (by simp [he])
  rw [coefficientSpaceKernel,(coefficientSpaceBump n).support_normed_eq] at hk
  have hn : ‖u‖ < 1/((n:ℝ)+1) := by simpa [coefficientSpaceBump] using hk
  have h1 : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr
    (by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith)
  have hp : |u.2.2| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le u.2).trans (norm_snd_le u)
  exact hp.trans (hn.le.trans h1)

theorem coefficientSpaceMollify_average (n : ℕ) (f : CoefficientSpace → ℝ) (z : CoefficientSpace) :
    coefficientSpaceMollify n f z = ∫ u, f (z-u) ∂coefficientSpaceKernelMeasure n := by
  rw [coefficientSpaceKernelMeasure,integral_withDensity_ofReal volume (coefficientSpaceKernel n)
    (coefficientSpaceKernel_smooth n).continuous.measurable.aemeasurable
    (ae_of_all _ (coefficientSpaceKernel_nonneg n))]
  rfl

theorem coefficientSpaceMollify_smooth (n : ℕ) (f : CoefficientSpace → ℝ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (coefficientSpaceMollify n f) :=
  (coefficientSpaceKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ)
    (coefficientSpaceKernel_smooth n) hf

theorem coefficientSpaceMollify_ae_tendsto (f : CoefficientSpace → ℝ)
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => coefficientSpaceMollify n f z) atTop (𝓝 (f z)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=coefficientSpaceBump) (K:=2) ?_ ?_ hf
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall (fun n => by
      change 1/((n:ℝ)+1) ≤ 2*(1/(2*((n:ℝ)+1)))
      have hn : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp
      norm_num)

theorem coefficientSpaceMollify_eq_right (n : ℕ) (f : CoefficientSpace → ℝ) :
    coefficientSpaceMollify n f = f ⋆[lsmul ℝ ℝ,volume] coefficientSpaceKernel n := by
  funext z
  rw [coefficientSpaceMollify,convolution_lsmul_swap,convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun _ => mul_comm _ _)

theorem coefficientSpaceMollify_congr_ae (n : ℕ) (f g : CoefficientSpace → ℝ)
    (he : f =ᵐ[volume] g) : coefficientSpaceMollify n f = coefficientSpaceMollify n g :=
  convolution_congr (lsmul ℝ ℝ) EventuallyEq.rfl he

def coefficientSpaceTests :=
  {φ : CoefficientSpace → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}

def HasWeakCoefficientDerivative (f D : CoefficientSpace → ℝ) (v : CoefficientSpace) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable D volume ∧
    ∀ φ : coefficientSpaceTests, (∫ z, D z*φ.val z)=-(∫ z, f z*fderiv ℝ φ.val z v)

def coefficientReflectedKernelTest (n : ℕ) (z : CoefficientSpace) : coefficientSpaceTests :=
  ⟨fun u => coefficientSpaceKernel n (z-u),
    (coefficientSpaceKernel_smooth n).comp (contDiff_const.sub contDiff_id),by
      let e : CoefficientSpace ≃ₜ CoefficientSpace :=
        { toFun := fun u => z-u
          invFun := fun u => z-u
          left_inv := fun u => sub_sub_cancel z u
          right_inv := fun u => sub_sub_cancel z u
          continuous_toFun := continuous_const.sub continuous_id
          continuous_invFun := continuous_const.sub continuous_id }
      exact (coefficientSpaceKernel_compact n).comp_homeomorph e⟩

theorem coefficientReflectedKernelTest_derivative (n : ℕ) (z u v : CoefficientSpace) :
    fderiv ℝ (coefficientReflectedKernelTest n z).val u v =
      -fderiv ℝ (coefficientSpaceKernel n) (z-u) v := by
  have hd := ((coefficientSpaceKernel_smooth n).differentiable (by simp) (z-u)).hasFDerivAt.comp u
    ((hasFDerivAt_const z u).sub (hasFDerivAt_id u))
  have hh := congrArg (fun A : CoefficientSpace →L[ℝ] ℝ => A v) hd.fderiv
  simpa only [coefficientReflectedKernelTest,Function.comp_def,ContinuousLinearMap.comp_apply,
    sub_apply,zero_apply,neg_apply,ContinuousLinearMap.id_apply,zero_sub,map_neg] using hh

theorem coefficientSpaceMollify_derivative_kernel (n : ℕ) (f : CoefficientSpace → ℝ)
    (hf : LocallyIntegrable f volume) (z v : CoefficientSpace) :
    fderiv ℝ (coefficientSpaceMollify n f) z v =
      ∫ u, f u*fderiv ℝ (coefficientSpaceKernel n) (z-u) v := by
  have hd := (coefficientSpaceKernel_compact n).hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hf ((coefficientSpaceKernel_smooth n).of_le (by simp : (1:ℕ∞) ≤ ∞)) z
  have hks : ContDiff ℝ ∞ (fderiv ℝ (coefficientSpaceKernel n)) :=
    (coefficientSpaceKernel_smooth n).fderiv_right (by simp)
  have hi := ((coefficientSpaceKernel_compact n).fderiv ℝ).convolutionExists_right
    ((lsmul ℝ ℝ).precompR CoefficientSpace) hf hks.continuous z
  rw [coefficientSpaceMollify_eq_right,hd.fderiv,convolution_def,integral_apply hi]
  rfl

/-- Only the indicated weak direction is required. In particular this
applies to rho in the factor direction without assuming a price derivative. -/
theorem coefficientSpaceMollify_weak_derivative (f D : CoefficientSpace → ℝ)
    (v : CoefficientSpace) (hw : HasWeakCoefficientDerivative f D v) (n : ℕ) (z : CoefficientSpace) :
    fderiv ℝ (coefficientSpaceMollify n f) z v = coefficientSpaceMollify n D z := by
  have hh := hw.2.2 (coefficientReflectedKernelTest n z)
  simp only [coefficientReflectedKernelTest_derivative,mul_neg,integral_neg,neg_neg] at hh
  rw [coefficientSpaceMollify_derivative_kernel n f hw.1 z v,← hh,
    coefficientSpaceMollify_eq_right,convolution_def]
  rfl

end
end LSV
