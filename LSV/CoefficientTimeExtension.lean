import LSV.LocalCoefficientMollification
import LSV.ScalarWeakBridge
import LSV.PeriodicCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Restriction of a space-time test to a factor section. -/
def factorTestSection (φ : smoothCompactTests) (t : ℝ) : scalarCompactTests :=
  ⟨fun y => φ (t,y),φ.property.1.comp (contDiff_const.prodMk contDiff_id),by
    apply HasCompactSupport.intro (φ.property.2.image continuous_snd)
    intro y hy
    exact Function.notMem_support.mp (fun h => hy ⟨(t,y),subset_closure h,rfl⟩)⟩

theorem factorTestSection_derivative (φ : smoothCompactTests) (t y : ℝ) :
    deriv (factorTestSection φ t : ℝ → ℝ) y = smoothTestDerivative (0,1) φ (t,y) := by
  have hd := (φ.property.1.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
  exact hd.deriv

/-- Sectionwise weak differentiation assembles by Fubini. There is no
time derivative or continuity in time in this statement. -/
theorem sectionwise_factor_weak_derivative (f D : ℝ × ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (hD : LocallyIntegrable D volume)
    (hsec : ∀ᵐ t : ℝ ∂volume,
      HasWeakScalarDerivative (fun y => f (t,y)) (fun y => D (t,y))) :
    HasWeakDirectionalDerivative f D (0,1) := by
  refine ⟨hf,hD,?_⟩
  intro φ
  have hs : ContDiff ℝ ∞ (smoothTestDerivative (0,1) φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hk := φ.property.2.fderiv_apply ℝ (0,1)
  have hLi := local_test_integrable D hD φ
  have hRi : Integrable (fun z => f z*smoothTestDerivative (0,1) φ z) volume := by
    simpa only [smul_eq_mul] using
      hf.integrable_smul_right_of_hasCompactSupport hs.continuous hk
  rw [Measure.volume_eq_prod ℝ ℝ] at hLi hRi ⊢
  rw [integral_prod _ hLi,integral_prod _ hRi,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hsec] with t ht
  have hh := ht.2.2 (factorTestSection φ t)
  simp_rw [factorTestSection_derivative] at hh
  exact hh

theorem constant_hasWeakScalarDerivative (A : ℝ) :
    HasWeakScalarDerivative (fun _ : ℝ => A) (fun _ => 0) := by
  refine ⟨continuous_const.locallyIntegrable,continuous_const.locallyIntegrable,?_⟩
  intro φ
  have hs := φ.property.1
  have hd : ∀ y, HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) y) y :=
    fun y => (hs.differentiable (by simp) y).hasDerivAt
  have hi : Integrable (deriv (φ : ℝ → ℝ)) volume :=
    (hs.continuous_deriv (by simp)).integrable_of_hasCompactSupport φ.property.2.deriv
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd hi
    (hs.continuous.integrable_of_hasCompactSupport φ.property.2)
  simp only [zero_mul,integral_zero,integral_const_mul,hz,mul_zero,neg_zero]

/-- Zero extension of a weak spatial derivative preserves its almost
everywhere G0 bounds. The exceptional set can meet the time endpoints. -/
theorem extendedFactorDrift_ae_growth (T : ℝ) (D : ℝ × ℝ → ℝ)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T},
        |D z| ≤ C*Real.exp (e*z.2^2)) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z : ℝ × ℝ ∂volume,
      |extendedFactorDrift T D z| ≤ C*Real.exp (e*z.2^2) := by
  intro e he
  obtain ⟨C,hC,hbound⟩ := hg e he
  refine ⟨C,hC,?_⟩
  have hb := (ae_restrict_iff' (measurableSet_Icc.preimage measurable_fst)).mp hbound
  filter_upwards [hb] with z hz
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedFactorDrift,ite_eq_left ht] using hz ht
  · simp only [extendedFactorDrift,ite_eq_right ht,abs_zero]
    positivity

theorem ae_factor_growth_locallyIntegrable (D : ℝ × ℝ → ℝ) (hm : Measurable D)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z : ℝ × ℝ ∂volume, |D z| ≤ C*Real.exp (e*z.2^2)) :
    LocallyIntegrable D volume := by
  obtain ⟨D₀,hm₀,heq,hg₀⟩ := factor_derivative_growth_representative D hm hg
  exact (factorGrowth_locallyIntegrable D₀ hm₀ hg₀).congr heq

/-- Constant extension in time of the diffusion has the zero extension
of its spatial weak derivative. Only sectionwise weak derivatives on the
original time interval are used; no temporal boundary term is created. -/
theorem extendedFactorDiffusion_weak_derivative (T A : ℝ) (hA : 0 < A)
    (η D : ℝ × ℝ → ℝ) (hm : Measurable η) (hDm : Measurable D)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T},
        |D z| ≤ C*Real.exp (e*z.2^2))
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun y => η (t,y)) (fun y => D (t,y))) :
    HasWeakDirectionalDerivative (extendedFactorDiffusion T A η)
      (extendedFactorDrift T D) (0,1) := by
  have hm₀ := extendedFactorDiffusion_measurable T A η hm
  have hb₀ := extendedFactorDiffusion_bounds T A hA η hη
  have hf := factorGrowth_locallyIntegrable _ hm₀
    (bounded_positive_factor_growth _ A hA.le hb₀)
  have hD := ae_factor_growth_locallyIntegrable _ (extendedFactorDrift_measurable T D hDm)
    (extendedFactorDrift_ae_growth T D hgD)
  apply sectionwise_factor_weak_derivative _ _ hf hD
  have hs := (ae_restrict_iff' measurableSet_Icc).mp hsec
  filter_upwards [hs] with t ht
  by_cases htime : t ∈ Icc 0 T
  · simpa only [extendedFactorDiffusion,extendedFactorDrift,ite_eq_left htime] using ht htime
  · simpa only [extendedFactorDiffusion,extendedFactorDrift,ite_eq_right htime] using
      constant_hasWeakScalarDerivative A

/-- Derivative estimates for the actual approximations, with assumptions
only on the original time interval. Derivative growth is almost everywhere,
as in H2; there is no new global regularity assumption on the coefficient. -/
theorem originalDiffusionApproximation_derivative_properties (T A : ℝ) (hA : 0 < A)
    (η D : ℝ × ℝ → ℝ) (hm : Measurable η) (hDm : Measurable D)
    (hη : ∀ t ∈ Icc 0 T, ∀ y, 0 < η (t,y) ∧ η (t,y) ≤ A)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T},
        |D z| ≤ C*Real.exp (e*z.2^2))
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun y => η (t,y)) (fun y => D (t,y))) :
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t y, |y| ≤ driftTorusRadius n →
      |deriv (fun s => originalDiffusionApproximation T A n η (t,s)) y| ≤ C*Real.exp (e*y^2)) ∧
    (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T},
      Tendsto (fun n => deriv (fun s => originalDiffusionApproximation T A n η (z.1,s)) z.2)
        atTop (𝓝 (D z))) := by
  have hm₀ := extendedFactorDiffusion_measurable T A η hm
  have hb₀ := extendedFactorDiffusion_bounds T A hA η hη
  have hw := extendedFactorDiffusion_weak_derivative T A hA η D hm hDm hη hgD hsec
  obtain ⟨hbound,hlim⟩ := periodicFactorDiffusion_weak_derivative_estimates _ _ hm₀
    (extendedFactorDrift_measurable T D hDm) A hA.le hb₀
    (extendedFactorDrift_ae_growth T D hgD) hw.2.2
  refine ⟨hbound,?_⟩
  filter_upwards [hlim.filter_mono ae_restrict_le,
    ae_restrict_mem (measurableSet_Icc.preimage measurable_fst)] with z hz ht
  simpa only [originalDiffusionApproximation,extendedFactorDrift,ite_eq_left ht] using hz

end
end LSV
