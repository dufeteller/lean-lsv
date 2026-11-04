import LSV.LocalDistributionBVRepresentative

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Support localization does not require global integrability. -/
theorem scalar_supported_integral_eq_interval (F α : ℝ → ℝ) (u v : ℝ)
    (huv : u ≤ v) (hα : Function.support α ⊆ Icc u v) :
    (∫ t, F t*α t) = ∫ t in u..v, F t*α t := by
  rw [intervalIntegral.integral_of_le huv,← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have ha : α t=0 := Function.notMem_support.mp (fun h => ht (hα h))
  simp [ha]

/-- Local L1 coefficients may be multiplied by a smooth supported test. -/
theorem scalar_integrable_supported_product (F : ℝ → ℝ) (u v : ℝ)
    (hF : IntegrableOn F (Icc u v) volume) (φ : scalarCompactTests)
    (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo u v) :
    Integrable (fun t => F t*φ t) volume := by
  have hi := hF.mul_continuousOn φ.property.1.continuous.continuousOn isCompact_Icc
  apply (integrableOn_iff_integrable_of_support_subset (by
    intro t ht
    have hp : φ t≠0 := fun hz => ht (by simp [hz])
    exact Ioo_subset_Icc_self (hs (subset_closure hp)))).mp hi

/-- The L1 primitive satisfies integration by parts with the actual smooth
compact test. The primitive's weak derivative is derived, not supplied. -/
theorem scalar_primitive_test_integration_by_parts (D : ℝ → ℝ) (u v : ℝ)
    (huv : u < v) (hD : IntervalIntegrable D volume u v)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo u v) :
    (∫ t, (∫ x in u..t, D x)*deriv (φ : ℝ → ℝ) t) = -(∫ t, D t*φ t) := by
  let P := fun t => ∫ x in u..t, D x
  have hu : u ∈ uIcc u v := by rw [uIcc_of_le huv.le]; exact ⟨le_rfl,huv.le⟩
  have hP : AbsolutelyContinuousOnInterval P u v :=
    hD.absolutelyContinuousOnInterval_intervalIntegral hu
  have hφ : AbsolutelyContinuousOnInterval (φ : ℝ → ℝ) u v :=
    (φ.property.1.of_le (by simp : (1:ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hφu : φ u=0 := Function.notMem_support.mp (fun h => (lt_irrefl u) (hs (subset_closure h)).1)
  have hφv : φ v=0 := Function.notMem_support.mp (fun h => (lt_irrefl v) (hs (subset_closure h)).2)
  have hi := hP.integral_mul_deriv_eq_deriv_mul hφ
  rw [hφu,hφv,mul_zero,mul_zero,sub_self,zero_sub] at hi
  have hd : (∫ t in u..v, deriv P t*φ t)=(∫ t in u..v, D t*φ t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hD.ae_hasDerivAt_integral] with t ht
    intro htu
    have hh : HasDerivAt P (D t) t := ht (uIoc_subset_uIcc htu) u hu
    change deriv P t*φ t=D t*φ t
    rw [hh.deriv]
  rw [hd] at hi
  have hsφ : Function.support (φ : ℝ → ℝ) ⊆ Icc u v :=
    (subset_closure.trans hs).trans Ioo_subset_Icc_self
  have hsd : Function.support (deriv (φ : ℝ → ℝ)) ⊆ Icc u v :=
    (support_deriv_subset.trans hs).trans Ioo_subset_Icc_self
  rw [scalar_supported_integral_eq_interval P (deriv (φ : ℝ → ℝ)) u v huv.le hsd,
    scalar_supported_integral_eq_interval D (φ : ℝ → ℝ) u v huv.le hsφ]
  exact hi

/-- Subtraction of the source primitive turns the actual distributional
inequality into positive tests for a nonpositive derivative. -/
theorem entropy_primitive_correction_weak_tests (E D : ℝ → ℝ) (u v : ℝ)
    (huv : u < v) (hD : IntervalIntegrable D volume u v)
    (hE : IntegrableOn E (Icc u v) volume)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo u v →
      (∀ t, 0 ≤ φ t) → -(∫ t, E t*deriv (φ : ℝ → ℝ) t) ≤ ∫ t, D t*φ t) :
    ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo u v →
      (∀ t, 0 ≤ φ t) → 0 ≤ ∫ t, (E t-(∫ x in u..t, D x))*deriv (φ : ℝ → ℝ) t := by
  intro φ hs hpos
  let P := fun t => ∫ x in u..t, D x
  have hu : u ∈ uIcc u v := by rw [uIcc_of_le huv.le]; exact ⟨le_rfl,huv.le⟩
  have hP := hD.absolutelyContinuousOnInterval_intervalIntegral hu
  have hPd : IntegrableOn P (Icc u v) volume := by
    have hpcont : ContinuousOn P (Icc u v) := by simpa [uIcc_of_le huv.le] using hP.continuousOn
    exact hpcont.integrableOn_compact isCompact_Icc
  have hderiv := φ.property.1.continuous_deriv (by simp : (1:ℕ∞) ≤ ∞)
  have hEi : Integrable (fun t => E t*deriv (φ : ℝ → ℝ) t) volume := by
    have ht : IntegrableOn (fun t => E t*deriv (φ : ℝ → ℝ) t) (Icc u v) volume :=
      hE.mul_continuousOn hderiv.continuousOn isCompact_Icc
    apply (integrableOn_iff_integrable_of_support_subset (by
      intro t ht
      have hd : deriv (φ : ℝ → ℝ) t ≠ 0 := fun hz => ht (by simp [hz])
      exact Ioo_subset_Icc_self (hs (support_deriv_subset hd)))).mp ht
  have hPi : Integrable (fun t => P t*deriv (φ : ℝ → ℝ) t) volume := by
    have ht := hPd.mul_continuousOn hderiv.continuousOn isCompact_Icc
    apply (integrableOn_iff_integrable_of_support_subset (by
      intro t ht
      have hd : deriv (φ : ℝ → ℝ) t ≠ 0 := fun hz => ht (by simp [hz])
      exact Ioo_subset_Icc_self (hs (support_deriv_subset hd)))).mp ht
  have he : (∫ t, (E t-P t)*deriv (φ : ℝ → ℝ) t)=
      (∫ t, E t*deriv (φ : ℝ → ℝ) t)-(∫ t, P t*deriv (φ : ℝ → ℝ) t) := by
    simp_rw [sub_mul]
    exact integral_sub hEi hPi
  rw [he,scalar_primitive_test_integration_by_parts D u v huv hD φ hs]
  linarith [hweak φ hs hpos]
end
end LSV
