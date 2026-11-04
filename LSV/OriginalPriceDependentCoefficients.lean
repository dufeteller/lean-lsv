import LSV.SpaceTimeDerivativeBudgets
import LSV.SpaceTimeCoefficientExtension

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def originalLogVarianceApproximation (T : ℝ) (n : ℕ) (ell : CoefficientSpace → ℝ) : CoefficientSpace → ℝ :=
  periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T ell)

def originalVarianceApproximation (T : ℝ) (n : ℕ) (ell : CoefficientSpace → ℝ) (z : CoefficientSpace) : ℝ :=
  Real.exp (originalLogVarianceApproximation T n ell z)

def originalCorrelationApproximation (T : ℝ) (n : ℕ) (rho : CoefficientSpace → ℝ) : CoefficientSpace → ℝ :=
  periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T rho)

/-- Properties of the actual price-dependent logarithm and its
exponential. The original field is only Borel in time. -/
theorem originalLogVarianceApproximation_properties (T : ℝ) (ell : CoefficientSpace → ℝ)
    (hm : Measurable ell)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2) :
    (∀ n, ContDiff ℝ ∞ (originalLogVarianceApproximation T n ell)) ∧
    (∀ n t y, Function.Periodic (fun x => originalLogVarianceApproximation T n ell (t,(x,y)))
      (2*driftTorusRadius n)) ∧
    (∀ n t x, Function.Periodic (fun y => originalLogVarianceApproximation T n ell (t,(x,y)))
      (2*driftTorusRadius n)) ∧
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |originalLogVarianceApproximation T n ell z| ≤ C+e*z.2.2^2) ∧
    (∀ n z, 0 < originalVarianceApproximation T n ell z) ∧
    (∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
      Tendsto (fun n => originalLogVarianceApproximation T n ell z) atTop (𝓝 (ell z)) ∧
      Tendsto (fun n => originalVarianceApproximation T n ell z) atTop (𝓝 (Real.exp (ell z)))) := by
  let f := extendedSpaceTimeCoefficient T ell
  have hm0 : Measurable f := extendedSpaceTimeCoefficient_measurable T ell hm
  have hg0 : CoefficientSubquadraticGrowth f := extendedSpaceTimeCoefficient_subquadratic T ell hg
  have hi := coefficientGrowth_locallyIntegrable f hm0 (coefficient_subquadratic_implies_growth f hg0)
  refine ⟨fun n => periodicSpaceTimeCoefficient_smooth n f hi,
    fun n t y => periodicSpaceTimeCoefficient_periodic_x n f t y,
    fun n t x => periodicSpaceTimeCoefficient_periodic_y n f t x,
    periodicSpaceTimeCoefficient_subquadratic f hm0 hg0,fun _ _ => Real.exp_pos _,?_⟩
  filter_upwards [(periodicSpaceTimeCoefficient_ae_tendsto f hi).filter_mono ae_restrict_le,
    ae_restrict_mem (measurableSet_Icc.preimage measurable_fst)] with z hz ht
  have hh : Tendsto (fun n => originalLogVarianceApproximation T n ell z) atTop (𝓝 (ell z)) := by
    simpa only [originalLogVarianceApproximation,f,extendedSpaceTimeCoefficient,ite_eq_left ht] using hz
  exact ⟨hh,Real.continuous_exp.continuousAt.tendsto.comp hh⟩

/-- Uniform G0 envelopes for V_n and 1/V_n follow from the logarithmic
bound. Positivity is constructed, not postulated for the approximations. -/
theorem originalVarianceApproximation_two_sided_growth (T : ℝ) (ell : CoefficientSpace → ℝ)
    (hm : Measurable ell)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2) :
    (∀ n, ContDiff ℝ ∞ (originalVarianceApproximation T n ell)) ∧
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ n z,
      originalVarianceApproximation T n ell z ≤ C*Real.exp (e*z.2.2^2) ∧
      (originalVarianceApproximation T n ell z)⁻¹ ≤ C*Real.exp (e*z.2.2^2)) := by
  have hp := originalLogVarianceApproximation_properties T ell hm hg
  refine ⟨fun n => (hp.1 n).exp,?_⟩
  intro e he
  obtain ⟨C,-,hb⟩ := hp.2.2.2.1 e he
  refine ⟨Real.exp C,Real.exp_pos C,?_⟩
  intro n z
  have hlog := hb n z
  have hplus := (le_abs_self (originalLogVarianceApproximation T n ell z)).trans hlog
  have hminus := (neg_le_abs (originalLogVarianceApproximation T n ell z)).trans hlog
  constructor
  · simpa only [Real.exp_add,originalVarianceApproximation] using Real.exp_le_exp.mpr hplus
  · simpa only [Real.exp_add,Real.exp_neg,originalVarianceApproximation] using Real.exp_le_exp.mpr hminus

/-- A generic directional statement used separately with the two spatial
derivatives of ell and with the factor derivative of rho. It assumes the
original weak derivative, not any formula for the approximating flux. -/
theorem originalSpaceTimeCoefficient_derivative_properties (T : ℝ)
    (f D : CoefficientSpace → ℝ) (hm : Measurable f) (hDm : Measurable D)
    (hg : CoefficientSubGaussianGrowth (extendedSpaceTimeCoefficient T f))
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
        |D z| ≤ C*Real.exp (e*z.2.2^2))
    (v : ℝ × ℝ)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakDirectionalDerivative (fun z => f (t,z)) (fun z => D (t,z)) v) :
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |fderiv ℝ (periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T f)) z (0,v)| ≤
        C*Real.exp (e*z.2.2^2)) ∧
    (∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
      Tendsto (fun n => fderiv ℝ (periodicSpaceTimeCoefficient n (extendedSpaceTimeCoefficient T f)) z (0,v))
        atTop (𝓝 (D z))) := by
  have hm0 := extendedSpaceTimeCoefficient_measurable T f hm
  have hDm0 := extendedSpaceTimeCoefficient_measurable T D hDm
  have hgD0 := extendedSpaceTimeCoefficient_ae_growth T D hgD
  have hi := coefficientGrowth_locallyIntegrable _ hm0 hg
  have hiD := (coefficientSpaceMollify_ae_growth _ hDm0 hgD0).1
  have hw := extendedSpaceTimeCoefficient_weak_derivative T f D v hi hiD hsec
  refine ⟨periodicSpaceTimeCoefficient_derivative_global_budget _ _ hm0 hg (0,v) hw hDm0 hgD0,?_⟩
  filter_upwards [(periodicSpaceTimeCoefficient_derivative_ae_tendsto _ _ (0,v) hw).filter_mono ae_restrict_le,
    ae_restrict_mem (measurableSet_Icc.preimage measurable_fst)] with z hz ht
  simpa only [extendedSpaceTimeCoefficient,ite_eq_left ht] using hz

theorem originalLogVarianceApproximation_derivative_properties (T : ℝ)
    (ell D : CoefficientSpace → ℝ) (hm : Measurable ell) (hDm : Measurable D)
    (hg : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
        |D z| ≤ C*Real.exp (e*z.2.2^2))
    (v : ℝ × ℝ)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakDirectionalDerivative (fun z => ell (t,z)) (fun z => D (t,z)) v) :
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |fderiv ℝ (originalLogVarianceApproximation T n ell) z (0,v)| ≤ C*Real.exp (e*z.2.2^2)) ∧
    (∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
      Tendsto (fun n => fderiv ℝ (originalLogVarianceApproximation T n ell) z (0,v)) atTop (𝓝 (D z))) :=
  originalSpaceTimeCoefficient_derivative_properties T ell D hm hDm
    (coefficient_subquadratic_implies_growth _ (extendedSpaceTimeCoefficient_subquadratic T ell hg)) hgD v hsec

/-- The correlation approximation preserves the strict correlation bound
and uses only its weak derivative in the factor coordinate. -/
theorem originalCorrelationApproximation_properties (T B : ℝ) (hB : 0 ≤ B)
    (rho D : CoefficientSpace → ℝ) (hm : Measurable rho) (hDm : Measurable D)
    (hb : ∀ t ∈ Icc 0 T, ∀ x y, |rho (t,(x,y))| ≤ B)
    (hgD : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
        |D z| ≤ C*Real.exp (e*z.2.2^2))
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakDirectionalDerivative (fun z => rho (t,z)) (fun z => D (t,z)) (0,1)) :
    (∀ n, ContDiff ℝ ∞ (originalCorrelationApproximation T n rho)) ∧
    (∀ n t y, Function.Periodic (fun x => originalCorrelationApproximation T n rho (t,(x,y)))
      (2*driftTorusRadius n)) ∧
    (∀ n t x, Function.Periodic (fun y => originalCorrelationApproximation T n rho (t,(x,y)))
      (2*driftTorusRadius n)) ∧
    (∀ n z, |originalCorrelationApproximation T n rho z| ≤ B) ∧
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n z,
      |fderiv ℝ (originalCorrelationApproximation T n rho) z coefficientFactorDirection| ≤ C*Real.exp (e*z.2.2^2)) ∧
    (∀ᵐ z ∂volume.restrict {z : CoefficientSpace | z.1 ∈ Icc 0 T},
      Tendsto (fun n => originalCorrelationApproximation T n rho z) atTop (𝓝 (rho z)) ∧
      Tendsto (fun n => fderiv ℝ (originalCorrelationApproximation T n rho) z coefficientFactorDirection)
        atTop (𝓝 (D z))) := by
  let f := extendedSpaceTimeCoefficient T rho
  have hm0 : Measurable f := extendedSpaceTimeCoefficient_measurable T rho hm
  have hb0 : ∀ z, |f z| ≤ B := extendedSpaceTimeCoefficient_bounded T rho B hB hb
  have hg0 : CoefficientSubGaussianGrowth f := by
    intro e he
    refine ⟨B,hB,fun z => (hb0 z).trans ?_⟩
    exact le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr (by positivity))
  have hi := coefficientGrowth_locallyIntegrable f hm0 hg0
  obtain ⟨hdb,hdl⟩ := originalSpaceTimeCoefficient_derivative_properties T rho D hm hDm hg0 hgD (0,1) hsec
  refine ⟨fun n => periodicSpaceTimeCoefficient_smooth n f hi,
    fun n t y => periodicSpaceTimeCoefficient_periodic_x n f t y,
    fun n t x => periodicSpaceTimeCoefficient_periodic_y n f t x,
    periodicSpaceTimeCoefficient_bounded f hm0 B hb0,hdb,?_⟩
  filter_upwards [(periodicSpaceTimeCoefficient_ae_tendsto f hi).filter_mono ae_restrict_le,hdl,
    ae_restrict_mem (measurableSet_Icc.preimage measurable_fst)] with z hz hdz ht
  refine ⟨?_,hdz⟩
  simpa only [originalCorrelationApproximation,f,extendedSpaceTimeCoefficient,ite_eq_left ht] using hz

end
end LSV
