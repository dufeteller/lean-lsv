import LSV.ScalarFrozenGaussianJointMeasurable
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Spatial Lipschitz regularity of the integrated variance is derived
from an almost-everywhere time hypothesis, as required by H1. -/
theorem scalarFrozenVariance_lipschitz_difference
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x y lo hi : ℝ) (hst : s≤t)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z))) :
    |scalarFrozenVariance a s t x-scalarFrozenVariance a s t y|≤(K:ℝ)*(t-s)*|x-y| := by
  have hx := scalarFrozenVariance_intervalIntegrable a ha s t x lo hi hst (fun u hu=>hb u hu x)
  have hy := scalarFrozenVariance_intervalIntegrable a ha s t y lo hi hst (fun u hu=>hb u hu y)
  have hm := intervalIntegral.integral_mono_ae_restrict hst (hx.sub hy).norm
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(K:ℝ)*|x-y|) volume s t)
    (hK.mono (fun u hu=>by simpa only [Real.dist_eq,Real.norm_eq_abs] using hu.dist_le_mul x y))
  calc
    _ = ‖∫ u in s..t,a (u,x)-a (u,y)‖ := by
      rw [intervalIntegral.integral_sub hx hy]; rfl
    _ ≤ ∫ u in s..t,‖a (u,x)-a (u,y)‖ := intervalIntegral.norm_integral_le_integral_norm hst
    _ ≤ ∫ u in s..t,(K:ℝ)*|x-y| := hm
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

/-- Comparison in variance using the same Gaussian envelope for all
intermediate variances. The distance factor is cancelled only after the
mean value theorem; the diagonal x=y is treated separately. -/
theorem scalarBackwardGaussian_variance_comparison
    (lo hi T τ U V x y L : ℝ) (hlo : 0<lo) (hτ : 0<τ) (hτT : τ≤T)
    (hU : U∈Icc (lo*τ) (hi*τ)) (hV : V∈Icc (lo*τ) (hi*τ))
    (hL : 0≤L) (hUV : |V-U|≤L*|x-y|) :
    |scalarBackwardGaussian V x y-scalarBackwardGaussian U x y|≤
      L/2*scalarFrozenDefectConstant lo hi T/Real.sqrt τ*
        gaussianPDFReal y (Real.toNNReal (4*hi*τ)) x := by
  let B := scalarFrozenDefectConstant lo hi T/Real.sqrt τ*
    gaussianPDFReal y (Real.toNNReal (4*hi*τ)) x/2
  have hB : 0≤B := by
    dsimp [B]
    exact div_nonneg (mul_nonneg (div_nonneg (scalarFrozenDefectConstant_nonnegative _ _ _)
      (Real.sqrt_nonneg _)) (gaussianPDFReal_nonneg _ _ _)) (by norm_num)
  have hDef := scalarFrozenDefectConstant_nonnegative lo hi T
  let f := fun A=>(x-y)*scalarBackwardGaussian A x y
  let f' := fun A=>(x-y)*(((x-y)^2/(2*A^2)-1/(2*A)-1/8)*scalarBackwardGaussian A x y)
  have hd (A) (hA : A∈Icc (lo*τ) (hi*τ)) : HasDerivWithinAt f (f' A) (Icc (lo*τ) (hi*τ)) A :=
    ((scalarBackwardGaussian_hasDerivAt_variance A x y ((mul_pos hlo hτ).trans_le hA.1)).const_mul
      (x-y)).hasDerivWithinAt
  have hdb (A) (hA : A∈Icc (lo*τ) (hi*τ)) : ‖f' A‖≤B := by
    have h := scalarGaussian_generator_weighted_bound lo hi T τ A x y hlo hτ hτT hA.1 hA.2
    have hApos := (mul_pos hlo hτ).trans_le hA.1
    dsimp [f']
    rw [scalarBackwardGaussian_variance_generator A x y hApos,abs_mul,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hsub := abs_sub (scalarGaussianSecond (y+A/2) A x) (scalarGaussianFirst (y+A/2) A x)
    have hh := mul_le_mul_of_nonneg_left hsub (abs_nonneg (x-y))
    change _≤_ at h
    dsimp [B]
    nlinarith
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hdb (convex_Icc _ _) hU hV
  have hm' : |x-y| * |scalarBackwardGaussian V x y-scalarBackwardGaussian U x y|≤B*|V-U| := by
    simpa only [f,← mul_sub,Real.norm_eq_abs,abs_mul] using hm
  have hh := hm'.trans (mul_le_mul_of_nonneg_left hUV hB)
  by_cases hz : x-y=0
  · have hVU : V=U := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa [hz] using hUV) (abs_nonneg _)))
    rw [hVU,sub_self,abs_zero]
    have hg := gaussianPDFReal_nonneg y (Real.toNNReal (4*hi*τ)) x
    positivity
  · have he : |scalarBackwardGaussian V x y-scalarBackwardGaussian U x y|≤L*B := by
      apply (mul_le_mul_iff_right₀ (abs_pos.mpr hz)).mp
      nlinarith [hh]
    convert he using 1 <;> dsimp [B] <;> ring

theorem scalarBackwardGaussian_eq_forward_pdf (A x y : ℝ) (hA : 0≤A) :
    scalarBackwardGaussian A x y=gaussianPDFReal (x-A/2) A.toNNReal y := by
  simp only [scalarBackwardGaussian,gaussianPDFReal,Real.coe_toNNReal _ hA]
  congr 2
  congr 1
  ring

/-- True comparison of terminal and initial freezing; the latter is the
normalised Gaussian. Its O(sqrt(t-s)) bound is uniform in both positions. -/
theorem scalarTerminalFrozenGaussian_initial_comparison
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x y lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z))) :
    |scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y|≤
      ((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s)*
        gaussianPDFReal x (Real.toNNReal (4*hi*(t-s))) y := by
  have hx := scalarFrozenVariance_bounds a ha s t x lo hi hst.le (fun u hu=>hb u hu x)
  have hy := scalarFrozenVariance_bounds a ha s t y lo hi hst.le (fun u hu=>hb u hu y)
  have hτ := sub_pos.mpr hst
  have hv := scalarFrozenVariance_lipschitz_difference a ha s t y x lo hi hst.le hb K hK
  rw [abs_sub_comm y x] at hv
  have hh := scalarBackwardGaussian_variance_comparison lo hi T (t-s)
    (scalarFrozenVariance a s t x) (scalarFrozenVariance a s t y) x y ((K:ℝ)*(t-s))
    hlo hτ hT hx hy (mul_nonneg K.coe_nonneg hτ.le) hv
  have hx0 := (mul_pos hlo hτ).trans_le hx.1
  have hy0 := (mul_pos hlo hτ).trans_le hy.1
  rw [scalarBackwardGaussian_eq_pdf _ _ _ hy0.le,scalarBackwardGaussian_eq_forward_pdf _ _ _ hx0.le] at hh
  change |scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y|≤_ at hh
  have hsym : gaussianPDFReal y (Real.toNNReal (4*hi*(t-s))) x=
      gaussianPDFReal x (Real.toNNReal (4*hi*(t-s))) y := by
    unfold gaussianPDFReal
    congr 2
    congr 1
    ring
  rw [hsym] at hh
  convert hh using 1
  have hsqrt : Real.sqrt (t-s)≠0 := (Real.sqrt_pos.mpr hτ).ne'
  have hsquare := Real.sq_sqrt hτ.le
  field_simp
  rw [hsquare]

/-- The terminal-frozen Gaussian is integrable, and its distance from the
normalised initial-frozen Gaussian has a uniform square-root-time budget.
No mass-one statement for the terminal-frozen kernel is assumed. -/
theorem scalarTerminalFrozenGaussian_initial_L1_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z))) :
    Integrable (scalarTerminalFrozenGaussian a s t x) ∧
      Integrable (fun y=>scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y) ∧
      (∫ y,|scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y|)≤
        ((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s) := by
  let C := ((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s)
  let V := Real.toNNReal (4*hi*(t-s))
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨le_rfl,hst.le⟩ x).1.trans (hb s ⟨le_rfl,hst.le⟩ x).2)
  have hV : V≠0 := ne_of_gt (Real.toNNReal_pos.mpr (by have hτ:=sub_pos.mpr hst; positivity))
  have hmt : Measurable (scalarTerminalFrozenGaussian a s t x) :=
    (scalarTerminalFrozenGaussian_joint_measurable a ha).comp
      ((measurable_const.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_id))
  have hmi : Measurable (scalarFrozenGaussian a s t x) :=
    (scalarFrozenGaussian_measurable a ha s t hst.le).comp (measurable_const.prodMk measurable_id)
  have hbound (y) : |scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y|≤
      C*gaussianPDFReal x V y := scalarTerminalFrozenGaussian_initial_comparison a ha s t x y lo hi T hst hlo hT hb K hK
  have hG := (integrable_gaussianPDFReal x V).const_mul C
  have hd : Integrable (fun y=>scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y) :=
    hG.mono' (hmt.sub hmi).aestronglyMeasurable (ae_of_all _ hbound)
  have ht : Integrable (scalarTerminalFrozenGaussian a s t x) :=
    (hd.add (scalarFrozenGaussian_integrable a s t x)).congr (ae_of_all _ (fun y=>sub_add_cancel _ _))
  refine ⟨ht,hd,?_⟩
  have hh := integral_mono_ae hd.abs hG (ae_of_all _ hbound)
  simpa only [integral_const_mul,integral_gaussianPDFReal_eq_one x hV,mul_one] using hh

/-- The actual defect of mass tends to zero at the same rate. -/
theorem scalarTerminalFrozenGaussian_mass_defect
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z))) :
    |(∫ y,scalarTerminalFrozenGaussian a s t x y)-1|≤
      ((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s) := by
  obtain ⟨hiZ,hd,hbound⟩ := scalarTerminalFrozenGaussian_initial_L1_bound a ha s t x lo hi T hst hlo hT hb K hK
  have hA := scalarFrozenVariance_pos a ha s t x lo hi hst hlo (fun u hu=>hb u hu x)
  rw [← scalarFrozenGaussian_mass a s t x hA,← integral_sub hiZ (scalarFrozenGaussian_integrable a s t x)]
  exact (norm_integral_le_integral_norm (f:=fun y=>scalarTerminalFrozenGaussian a s t x y-
    scalarFrozenGaussian a s t x y)).trans hbound

/-- Quantitative terminal-freezing error for every bounded Borel test. -/
theorem scalarTerminalFrozenGaussian_bounded_test_error
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z)))
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hfb : ∀ y,|f y|≤B) :
    |∫ y,f y*(scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y)|≤
      B*(((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s)) := by
  obtain ⟨_,hd,hbudget⟩ := scalarTerminalFrozenGaussian_initial_L1_bound a ha s t x lo hi T hst hlo hT hb K hK
  let D := fun y=>scalarTerminalFrozenGaussian a s t x y-scalarFrozenGaussian a s t x y
  have hbd (y) : ‖f y*D y‖≤B*|D y| := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hfb y) (abs_nonneg _)
  have hm : AEStronglyMeasurable (fun y=>f y*D y) volume := hf.aestronglyMeasurable.mul hd.aestronglyMeasurable
  have hi : Integrable (fun y=>f y*D y) := (hd.abs.const_mul B).mono' hm (ae_of_all _ hbd)
  calc
    _ ≤ ∫ y,‖f y*D y‖ := norm_integral_le_integral_norm (fun y=>f y*D y)
    _ ≤ ∫ y,B*|D y| := integral_mono_ae hi.norm (hd.abs.const_mul B) (ae_of_all _ hbd)
    _ = B*(∫ y,|D y|) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hB

theorem scalarTerminalFrozenGaussian_bounded_pairing_difference
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ u ∂volume.restrict (Icc s t),LipschitzWith K (fun z=>a (u,z)))
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hfb : ∀ y,|f y|≤B) :
    |(∫ y,f y*scalarTerminalFrozenGaussian a s t x y)-
      (∫ y,f y*scalarFrozenGaussian a s t x y)|≤
      B*(((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)*Real.sqrt (t-s)) := by
  have hz := (scalarTerminalFrozenGaussian_initial_L1_bound a ha s t x lo hi T hst hlo hT hb K hK).1
  have hfb' : ∀ᵐ y ∂volume,‖f y‖≤B := ae_of_all _ hfb
  have hzt := hz.bdd_mul hf.aestronglyMeasurable hfb'
  have hzi := (scalarFrozenGaussian_integrable a s t x).bdd_mul hf.aestronglyMeasurable hfb'
  rw [← integral_sub hzt hzi]
  simp_rw [← mul_sub]
  exact scalarTerminalFrozenGaussian_bounded_test_error a ha s t x lo hi T hst hlo hT hb K hK f hf B hB hfb

end
end LSV
