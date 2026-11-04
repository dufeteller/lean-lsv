import LSV.ScalarConstructedH2
import LSV.ScalarVariationalEquation

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalar_periodic_weak_add (T L : ℝ) (f F g G : ℝ × ℝ → ℝ)
    (hf : HasScalarPeriodicWeakDerivative T L f F)
    (hg : HasScalarPeriodicWeakDerivative T L g G) :
    HasScalarPeriodicWeakDerivative T L (fun tx => f tx+g tx) (fun tx => F tx+G tx) := by
  refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
  intro φ
  simp only [add_mul]
  rw [integral_add (scalar_periodic_product_integrable T L F _ hf.2.1 φ.property.1.continuous)
      (scalar_periodic_product_integrable T L G _ hg.2.1 φ.property.1.continuous),
    integral_add (scalar_periodic_product_integrable T L f _ hf.1 (scalarPeriodicDerivative_continuous L φ))
      (scalar_periodic_product_integrable T L g _ hg.1 (scalarPeriodicDerivative_continuous L φ)),
    hf.2.2 φ,hg.2.2 φ]
  ring

theorem scalar_periodic_weak_div_const (T L : ℝ) (f F : ℝ × ℝ → ℝ) (c : ℝ)
    (hf : HasScalarPeriodicWeakDerivative T L f F) :
    HasScalarPeriodicWeakDerivative T L (fun tx => f tx/c) (fun tx => F tx/c) := by
  refine ⟨hf.1.div_const c,hf.2.1.div_const c,?_⟩
  intro φ
  simp_rw [div_mul_eq_mul_div,integral_div,hf.2.2 φ,neg_div]

namespace SmoothPeriodicScalarInput

/-- The L2 right hand side of the scalar equation after constructing two
spatial weak derivatives. Here partialY denotes the scalar space coordinate. -/
def scalarParabolicRhs (d : SmoothPeriodicScalarInput) (Q R : ℝ × ℝ → ℝ)
    (tx : ℝ × ℝ) : ℝ :=
  (d.a tx*R tx+(2*partialY d.a tx+d.a tx)*Q tx+
    (partialY (partialY d.a) tx+partialY d.a tx)*d.weakDensity tx)/2

theorem scalarParabolicCurrent_weak_derivative (d : SmoothPeriodicScalarInput)
    (Q R : ℝ × ℝ → ℝ)
    (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hR : HasScalarPeriodicWeakDerivative d.T d.L Q R) :
    HasScalarPeriodicWeakDerivative d.T d.L (d.scalarParabolicCurrent Q)
      (d.scalarParabolicRhs Q R) := by
  have h₁ := scalar_periodic_weak_product d.T d.L Q R d.a hR d.smooth_a d.periodic_a
  have h₂ := scalar_periodic_weak_product d.T d.L d.weakDensity Q (partialY d.a) hQ
    (smooth_partialY d.a d.smooth_a) (partialY_spatial_periodic d.a d.smooth_a d.L d.periodic_a)
  have h₃ := scalar_periodic_weak_product d.T d.L d.weakDensity Q d.a hQ d.smooth_a d.periodic_a
  have h := scalar_periodic_weak_div_const d.T d.L _ _ 2
    (scalar_periodic_weak_add d.T d.L _ _ _ _
      (scalar_periodic_weak_add d.T d.L _ _ _ _ h₁ h₂) h₃)
  convert h using 1 <;> funext tx <;> simp only [scalarParabolicCurrent,scalarParabolicRhs] <;> ring

theorem scalarParabolicRhs_square_integrable (d : SmoothPeriodicScalarInput)
    (Q R : ℝ × ℝ → ℝ)
    (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hR : HasScalarPeriodicWeakDerivative d.T d.L Q R)
    (hq2 : Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L))
    (hQ2 : Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L))
    (hR2 : Integrable (fun tx => (R tx)^2) (activePriceMeasure d.T d.L)) :
    Integrable (fun tx => (d.scalarParabolicRhs Q R tx)^2) (activePriceMeasure d.T d.L) := by
  have ha := d.smooth_a.continuous
  have hx := (smooth_partialY d.a d.smooth_a).continuous
  have hxx := (smooth_partialY _ (smooth_partialY d.a d.smooth_a)).continuous
  have hb : Continuous (fun tx => 2*partialY d.a tx+d.a tx) := (continuous_const.mul hx).add ha
  have hc := hxx.add hx
  have hm₁ := ha.aestronglyMeasurable.mul hR.2.1.aestronglyMeasurable
  have hm₂ := hb.aestronglyMeasurable.mul hQ.2.1.aestronglyMeasurable
  have hm₃ := hc.aestronglyMeasurable.mul hQ.1.aestronglyMeasurable
  have hi₁ := scalar_periodic_square_product_integrable d.T d.L R d.a hR2 ha
  have hi₂ := scalar_periodic_square_product_integrable d.T d.L Q
    (fun tx => 2*partialY d.a tx+d.a tx) hQ2 hb
  have hi₃ := scalar_periodic_square_product_integrable d.T d.L d.weakDensity
    (fun tx => partialY (partialY d.a) tx+partialY d.a tx) hq2 hc
  have hi := integrable_square_add (hm₁.add hm₂) hm₃
    (integrable_square_add hm₁ hm₂ hi₁ hi₂) hi₃
  simpa only [scalarParabolicRhs,div_pow,Pi.add_apply,Pi.mul_apply] using hi.div_const ((2:ℝ)^2)

/-- The time distribution is represented by the L2 function above on every
separable smooth periodic test, including its initial boundary term. This
does not assert classical time differentiability of the chosen density. -/
theorem weakDensity_parabolic_tensor (d : SmoothPeriodicScalarInput)
    (Q R : ℝ × ℝ → ℝ)
    (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hR : HasScalarPeriodicWeakDerivative d.T d.L Q R)
    (χ β : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hp : Function.Periodic χ d.L)
    (hβ : ContDiff ℝ ∞ β) (B : NNReal) (hLip : LipschitzWith B β) (hT : β d.T=0) :
    (∫ tx, d.weakDensity tx*(deriv β tx.1*χ tx.2) ∂activePriceMeasure d.T d.L)+
      (∫ tx, d.scalarParabolicRhs Q R tx*(β tx.1*χ tx.2) ∂activePriceMeasure d.T d.L)+
      β 0*(∫ x in Icc 0 d.L, d.r x*χ x)=0 := by
  have hw := (d.scalarParabolicCurrent_weak_derivative Q R hQ hR).2.2
    (scalarTensorTest d.L β χ hβ hχ hp)
  simp_rw [scalarTensorTest_derivative] at hw
  have he := d.weakDensity_divergence_equation Q hQ χ β hχ hp hβ B hLip hT
  change (∫ tx, d.scalarParabolicRhs Q R tx*(β tx.1*χ tx.2) ∂activePriceMeasure d.T d.L)=
    -(∫ tx, d.scalarParabolicCurrent Q tx*(β tx.1*deriv χ tx.2) ∂activePriceMeasure d.T d.L) at hw
  rw [hw]
  linarith

end SmoothPeriodicScalarInput
end
end LSV
