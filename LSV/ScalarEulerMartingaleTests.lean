import LSV.ScalarEulerQuadraticCompensator
import LSV.ScalarPolygonalPath
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Bounded observables measurable at the earlier time can multiply a
martingale identity. Integrability is derived from boundedness. -/
theorem martingale_integral_mul_past {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (m n : ℕ) (hmn : m≤n) (F : Ω → ℝ)
    (hF : StronglyMeasurable[ℱ m] F) (B : ℝ) (hB : ∀ z,|F z|≤B) :
    (∫ z,F z*(M n z-M m z) ∂μ)=0 := by
  have hInt (k : ℕ) : Integrable (fun z=>F z*M k z) μ := by
    apply Integrable.mono' ((hM.integrable k).norm.const_mul B)
      ((hF.mono (ℱ.le m)).mul (hM.stronglyMeasurable k |>.mono (ℱ.le k))).aestronglyMeasurable
    exact ae_of_all _ (fun z=>by
      change ‖F z*M k z‖≤B*‖M k z‖
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
  have hc := condExp_mul_of_stronglyMeasurable_left hF (hInt n) (hM.integrable n)
  have he := integral_congr_ae (hc.trans (EventuallyEq.rfl.mul (hM.condExp_ae_eq hmn)))
  rw [integral_condExp (ℱ.le m)] at he
  change (∫ z,F z*M n z ∂μ)=(∫ z,F z*M m z ∂μ) at he
  simp_rw [mul_sub]
  rw [integral_sub (hInt n) (hInt m),he,sub_self]

theorem scalarPolygonal_prefix (N n : ℕ) (h : ℝ) (hh : 0<h)
    (t : ℝ) (ht : t≤(n:ℝ)*h) (z : ℕ → ℝ) :
    scalarPolygonal N h (scalarPastExtension n (frestrictLe n z)) t=
      scalarPolygonal N h z t := by
  unfold scalarPolygonal
  have hz0 : scalarPastExtension n (frestrictLe n z) 0=z 0 := by
    simp [scalarPastExtension,frestrictLe_apply]
  rw [hz0]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkn : k<n
  · simp [scalarPastExtension,show k≤n by omega,show k+1≤n by omega,frestrictLe_apply]
  · have hnk : n≤k := Nat.le_of_not_gt hkn
    have htk : t/h≤k := (div_le_iff₀ hh).mpr
      (ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnk) hh.le))
    have hw : scalarGridRamp k (t/h)=0 := by
      simp [scalarGridRamp,max_eq_left (sub_nonpos.mpr htk)]
    simp [hw]

/-- A path observable only uses coordinates at times no later than s. -/
def ScalarPathPast {T : ℝ} (s : ℝ) (F : C(Icc (0:ℝ) T,ℝ) → ℝ) : Prop :=
  ∀ z w,(∀ u : Icc (0:ℝ) T,u.1≤s→z u=w u)→F z=F w

theorem scalarPolygonal_past_observable (T : ℝ) (N n : ℕ) (h : ℝ) (hh : 0<h)
    (s : ℝ) (hs : s≤(n:ℝ)*h) (F : C(Icc (0:ℝ) T,ℝ) → ℝ)
    (hF : Measurable F) (hp : ScalarPathPast s F) :
    StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ) n]
      (fun z=>F (scalarPolygonalPath T N h z)) := by
  apply scalar_prefix_stronglyMeasurable n _
    (hF.comp (scalarPolygonalPath_measurable T N h))
  intro z
  apply hp
  intro u hu
  exact scalarPolygonal_prefix N n h hh u.1 (hu.trans hs) z

namespace OriginalLSVCoefficientValues

/-- Both discrete martingale identities hold against the very same bounded
continuous-path observable. The grid time may lie just after the observable's
last time, so no anticipative interpolation is hidden here. -/
theorem scalarEuler_martingale_path_tests (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (N m n : ℕ) (hmn : m≤n)
    (s : ℝ) (hs : s≤(m:ℝ)*h) (F : C(Icc (0:ℝ) d.T,ℝ) →ᵇ ℝ)
    (hp : ScalarPathPast s F) :
    (∫ z,F (scalarPolygonalPath d.T N h z)*
      (d.scalarEulerCompensated h n z-d.scalarEulerCompensated h m z)
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))=0 ∧
    (∫ z,F (scalarPolygonalPath d.T N h z)*
      (d.scalarEulerSquareCompensated h n z-d.scalarEulerSquareCompensated h m z)
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))=0 := by
  have hF := scalarPolygonal_past_observable d.T N m h hh s hs F F.continuous.measurable hp
  have hb (z : ℕ → ℝ) : |F (scalarPolygonalPath d.T N h z)|≤‖F‖ :=
    F.norm_coe_le_norm _
  constructor
  · exact martingale_integral_mul_past _ _ _ (d.scalarEulerCompensated_martingale h hh μ₀)
      m n hmn _ hF ‖F‖ hb
  · exact martingale_integral_mul_past _ _ _ (d.scalarEulerSquareCompensated_martingale h hh μ₀)
      m n hmn _ hF ‖F‖ hb

end OriginalLSVCoefficientValues
end
end LSV
