import LSV.SpaceTimeCoefficientBounds
import LSV.CoefficientTimeExtension

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def extendedSpaceTimeCoefficient (T : ℝ) (f : CoefficientSpace → ℝ) (z : CoefficientSpace) : ℝ :=
  if z.1 ∈ Icc 0 T then f z else 0

theorem extendedSpaceTimeCoefficient_measurable (T : ℝ) (f : CoefficientSpace → ℝ)
    (hm : Measurable f) : Measurable (extendedSpaceTimeCoefficient T f) :=
  hm.piecewise (measurableSet_Icc.preimage measurable_fst) measurable_const

theorem extendedSpaceTimeCoefficient_growth (T : ℝ) (f : CoefficientSpace → ℝ)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |f (t,(x,y))| ≤ C*Real.exp (e*y^2)) :
    CoefficientSubGaussianGrowth (extendedSpaceTimeCoefficient T f) := by
  intro e he
  obtain ⟨C,hC,hb⟩ := hg e he
  refine ⟨C,hC,?_⟩
  intro z
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedSpaceTimeCoefficient,ite_eq_left ht] using hb z.1 ht z.2.1 z.2.2
  · simp only [extendedSpaceTimeCoefficient,ite_eq_right ht,abs_zero]
    positivity

theorem extendedSpaceTimeCoefficient_subquadratic (T : ℝ) (f : CoefficientSpace → ℝ)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |f (t,(x,y))| ≤ C+e*y^2) :
    CoefficientSubquadraticGrowth (extendedSpaceTimeCoefficient T f) := by
  intro e he
  obtain ⟨C,hC,hb⟩ := hg e he
  refine ⟨C,hC,?_⟩
  intro z
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedSpaceTimeCoefficient,ite_eq_left ht] using hb z.1 ht z.2.1 z.2.2
  · simp only [extendedSpaceTimeCoefficient,ite_eq_right ht,abs_zero]
    positivity

theorem extendedSpaceTimeCoefficient_bounded (T : ℝ) (f : CoefficientSpace → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ t ∈ Icc 0 T, ∀ x y, |f (t,(x,y))| ≤ B) :
    ∀ z, |extendedSpaceTimeCoefficient T f z| ≤ B := by
  intro z
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedSpaceTimeCoefficient,ite_eq_left ht] using hb z.1 ht z.2.1 z.2.2
  · simpa only [extendedSpaceTimeCoefficient,ite_eq_right ht,abs_zero] using hB

theorem extendedSpaceTimeCoefficient_ae_growth (T : ℝ) (D : CoefficientSpace → ℝ)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
        |D z| ≤ C*Real.exp (e*z.2.2^2)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume, |extendedSpaceTimeCoefficient T D z| ≤ C*Real.exp (e*z.2.2^2) := by
  intro e he
  obtain ⟨C,hC,hb⟩ := hg e he
  refine ⟨C,hC,?_⟩
  have hh := (ae_restrict_iff' (measurableSet_Icc.preimage measurable_fst)).mp hb
  filter_upwards [hh] with z hz
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedSpaceTimeCoefficient,ite_eq_left ht] using hz ht
  · simp only [extendedSpaceTimeCoefficient,ite_eq_right ht,abs_zero]
    positivity

def coefficientSpatialTestSection (φ : coefficientSpaceTests) (t : ℝ) : smoothCompactTests :=
  ⟨fun z => φ.val (t,z),φ.property.1.comp (contDiff_const.prodMk contDiff_id),by
    apply HasCompactSupport.intro (φ.property.2.image continuous_snd)
    intro z hz
    exact Function.notMem_support.mp (fun h => hz ⟨(t,z),subset_closure h,rfl⟩)⟩

theorem coefficientSpatialTestSection_derivative (φ : coefficientSpaceTests) (t : ℝ) (z v : ℝ × ℝ) :
    smoothTestDerivative v (coefficientSpatialTestSection φ t) z = fderiv ℝ φ.val (t,z) (0,v) := by
  have hd := (φ.property.1.differentiable (by simp) (t,z)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜:=ℝ) t z).prodMk (hasFDerivAt_id z))
  have hh := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) hd.fderiv
  exact hh

/-- Fubini assembles spatial weak derivatives into space-time weak
derivatives. No derivative in time or in the other spatial direction occurs. -/
theorem sectionwise_coefficient_weak_derivative (f D : CoefficientSpace → ℝ) (v : ℝ × ℝ)
    (hf : LocallyIntegrable f volume) (hD : LocallyIntegrable D volume)
    (hsec : ∀ᵐ t ∂volume, HasWeakDirectionalDerivative (fun z => f (t,z)) (fun z => D (t,z)) v) :
    HasWeakCoefficientDerivative f D (0,v) := by
  refine ⟨hf,hD,?_⟩
  intro φ
  have hs : ContDiff ℝ ∞ (fun z => fderiv ℝ φ.val z (0,v)) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hk := φ.property.2.fderiv_apply ℝ (0,v)
  have hiL : Integrable (fun z => D z*φ.val z) volume := by
    simpa only [smul_eq_mul] using
      hD.integrable_smul_right_of_hasCompactSupport φ.property.1.continuous φ.property.2
  have hiR : Integrable (fun z => f z*fderiv ℝ φ.val z (0,v)) volume := by
    simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hs.continuous hk
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hiL hiR ⊢
  rw [integral_prod _ hiL,integral_prod _ hiR,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hsec] with t ht
  have hh := ht.2.2 (coefficientSpatialTestSection φ t)
  simp_rw [coefficientSpatialTestSection_derivative] at hh
  exact hh

theorem extendedSpaceTimeCoefficient_weak_derivative (T : ℝ)
    (f D : CoefficientSpace → ℝ) (v : ℝ × ℝ)
    (hf : LocallyIntegrable (extendedSpaceTimeCoefficient T f) volume)
    (hD : LocallyIntegrable (extendedSpaceTimeCoefficient T D) volume)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakDirectionalDerivative (fun z => f (t,z)) (fun z => D (t,z)) v) :
    HasWeakCoefficientDerivative (extendedSpaceTimeCoefficient T f)
      (extendedSpaceTimeCoefficient T D) (0,v) := by
  apply sectionwise_coefficient_weak_derivative _ _ v hf hD
  have hh := (ae_restrict_iff' measurableSet_Icc).mp hsec
  filter_upwards [hh] with t ht
  by_cases htime : t ∈ Icc 0 T
  · simpa only [extendedSpaceTimeCoefficient,ite_eq_left htime] using ht htime
  · simp only [extendedSpaceTimeCoefficient,ite_eq_right htime]
    refine ⟨continuous_const.locallyIntegrable,continuous_const.locallyIntegrable,?_⟩
    intro φ
    simp only [zero_mul,integral_zero,neg_zero]

end
end LSV
