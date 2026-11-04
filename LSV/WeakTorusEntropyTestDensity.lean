import LSV.WeakTorusEntropyCoercivity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A countable dense parameter family upgrades testwise almost-everywhere
identities to a single full-measure set when each pairing is continuous. -/
theorem continuous_test_family_common_ae
    {X A : Type*} [MeasurableSpace X] {μ : Measure X}
    [TopologicalSpace A] [TopologicalSpace.SeparableSpace A] [Nonempty A]
    (F : X → A → ℝ) (hc : ∀ᵐ x ∂μ,Continuous (F x))
    (he : ∀ a,∀ᵐ x ∂μ,F x a=0) :
    ∀ᵐ x ∂μ,∀ a,F x a=0 := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq A
  have hh : ∀ᵐ x ∂μ,∀ n : ℕ,F x (u n)=0 := ae_all_iff.mpr (fun n => he (u n))
  filter_upwards [hc,hh] with x hcx hx
  have hid := Continuous.ext_on hu hcx continuous_const (by
    rintro _ ⟨n,rfl⟩
    exact hx n)
  intro a
  exact congrFun hid a

/-- Integrating an L1 coefficient against a compact continuous test is a
continuous functional of the test in the uniform topology. -/
theorem continuous_compact_L1_pairing
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} (p : K → ℝ) (hp : Integrable p μ) :
    Continuous (fun f : C(K,ℝ) => ∫ y,p y*f y ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro f0
  apply continuousAt_of_dominated (bound:=fun y => abs (p y) * (‖f0‖+1))
  · exact Eventually.of_forall (fun f => hp.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
  · have hn : ∀ᶠ f : C(K,ℝ) in 𝓝 f0,‖f‖<‖f0‖+1 :=
      continuous_norm.continuousAt.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hn] with f hf
    exact ae_of_all _ (fun y => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((f.norm_coe_le_norm y).trans hf.le) (abs_nonneg _))
  · exact hp.abs.mul_const _
  · exact ae_of_all _ (fun y => continuousAt_const.mul (continuous_eval_const y).continuousAt)

def supportedScalarFibreTests (L : ℝ) :=
  {φ : scalarCompactTests // tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L}

def scalarFibreTestJet (L : ℝ) (φ : supportedScalarFibreTests L) :
    C(Icc (0:ℝ) L,ℝ) × C(Icc (0:ℝ) L,ℝ) :=
  (⟨fun y => φ.val y,φ.val.property.1.continuous.comp continuous_subtype_val⟩,
   ⟨fun y => deriv (φ.val : ℝ → ℝ) y,
    (φ.val.property.1.continuous_deriv (by simp : (1:ℕ∞)≤∞)).comp continuous_subtype_val⟩)

/-- The factor-test family is separable in the joint norm of the test and
its first derivative. Thus no uncountable intersection of null sets is used. -/
theorem weak_fibre_tests_common_ae
    {X : Type*} [MeasurableSpace X] {κ : Measure X} [SFinite κ]
    (p D : X × ℝ → ℝ) (L : ℝ)
    (hp : Integrable p (κ.prod (volume.restrict (Icc 0 L))))
    (hD : Integrable D (κ.prod (volume.restrict (Icc 0 L))))
    (hw : ∀ φ : scalarCompactTests,tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L →
      ∀ᵐ x ∂κ,-(∫ y,p (x,y)*deriv (φ : ℝ → ℝ) y)=∫ y,D (x,y)*φ y) :
    ∀ᵐ x ∂κ,∀ φ : scalarCompactTests,tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L →
      -(∫ y,p (x,y)*deriv (φ : ℝ → ℝ) y)=∫ y,D (x,y)*φ y := by
  let K := Icc (0:ℝ) L
  let ν : Measure K := volume.comap Subtype.val
  let A := Set.range (scalarFibreTestJet L)
  let φ0 : supportedScalarFibreTests L := ⟨⟨fun _ => 0,contDiff_const,by simp [HasCompactSupport]⟩,by simp⟩
  letI : Nonempty A := ⟨⟨scalarFibreTestJet L φ0,mem_range_self _⟩⟩
  let F : X → A → ℝ := fun x a =>
    (∫ y : K,p (x,y)*a.val.2 y ∂ν)+(∫ y : K,D (x,y)*a.val.1 y ∂ν)
  have hc : ∀ᵐ x ∂κ,Continuous (F x) := by
    filter_upwards [hp.prod_right_ae,hD.prod_right_ae] with x hpx hDx
    have hpi : Integrable (fun y : K => p (x,y)) ν :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hpx
    have hDi : Integrable (fun y : K => D (x,y)) ν :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hDx
    exact ((continuous_compact_L1_pairing _ hpi).comp (continuous_snd.comp continuous_subtype_val)).add
      ((continuous_compact_L1_pairing _ hDi).comp (continuous_fst.comp continuous_subtype_val))
  have hloc (u : ℝ → ℝ) (φ : supportedScalarFibreTests L) :
      (∫ y : K,u y*(scalarFibreTestJet L φ).1 y ∂ν)=∫ y,u y*φ.val y := by
    change (∫ y : K,u y*φ.val y ∂volume.comap Subtype.val)=_
    change (∫ y : Icc (0:ℝ) L, (fun z : ℝ => u z * φ.val.val z) y ∂volume.comap Subtype.val) = _
    rw [integral_subtype_comap measurableSet_Icc (fun z : ℝ => u z * φ.val.val z)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : φ.val y=0 := image_eq_zero_of_notMem_tsupport
      (fun h => hy (Ioo_subset_Icc_self (φ.property h)))
    simp [hz]
  have hlocD (u : ℝ → ℝ) (φ : supportedScalarFibreTests L) :
      (∫ y : K,u y*(scalarFibreTestJet L φ).2 y ∂ν)=∫ y,u y*deriv (φ.val : ℝ → ℝ) y := by
    change (∫ y : K,u y*deriv (φ.val : ℝ → ℝ) y ∂volume.comap Subtype.val)=_
    change (∫ y : Icc (0:ℝ) L, (fun z : ℝ => u z * deriv φ.val.val z) y ∂volume.comap Subtype.val) = _
    rw [integral_subtype_comap measurableSet_Icc (fun z : ℝ => u z * deriv φ.val.val z)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [deriv_of_notMem_tsupport (fun h => hy (Ioo_subset_Icc_self (φ.property h))),mul_zero]
  have he : ∀ a,∀ᵐ x ∂κ,F x a=0 := by
    intro a
    obtain ⟨φ,hφ⟩ := a.property
    filter_upwards [hw φ.val φ.property] with x hx
    dsimp [F]
    rw [← hφ]
    have hpEq := hlocD (fun y => p (x,y)) φ
    have hdEq := hloc (fun y => D (x,y)) φ
    linarith
  have hall := continuous_test_family_common_ae F hc he
  filter_upwards [hall] with x hx
  intro φ hφ
  have hh := hx ⟨scalarFibreTestJet L ⟨φ,hφ⟩,mem_range_self _⟩
  dsimp [F] at hh
  have hpEq := hlocD (fun y => p (x,y)) ⟨φ,hφ⟩
  have hdEq := hloc (fun y => D (x,y)) ⟨φ,hφ⟩
  linarith

end
end LSV
