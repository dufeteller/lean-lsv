import LSV.ScalarDensityWeakEquation

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarPeriodicMul (L : ℝ) (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t, Function.Periodic (fun y => a (t,y)) L) (φ : scalarPeriodicTests L) :
    scalarPeriodicTests L :=
  ⟨fun ty => a ty*φ ty,ha.mul φ.property.1,fun t => (hp t).mul (φ.property.2 t)⟩

theorem scalarPeriodicMul_derivative (L : ℝ) (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t, Function.Periodic (fun y => a (t,y)) L) (φ : scalarPeriodicTests L) (ty : ℝ × ℝ) :
    scalarPeriodicDerivative L (scalarPeriodicMul L a ha hp φ) ty=
      partialY a ty*φ ty+a ty*scalarPeriodicDerivative L φ ty := by
  have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (0,1))
    (((ha.differentiable (by simp) ty).hasFDerivAt.mul
      (φ.property.1.differentiable (by simp) ty).hasFDerivAt).fderiv)
  change fderiv ℝ (fun z => a z*φ z) ty (0,1)=
    a ty*(fderiv ℝ (φ : ℝ × ℝ → ℝ) ty (0,1))+φ ty*(fderiv ℝ a ty (0,1)) at he
  change fderiv ℝ (fun z => a z*φ z) ty (0,1)=_
  rw [he]
  change a ty*(fderiv ℝ (φ : ℝ × ℝ → ℝ) ty (0,1))+φ ty*(fderiv ℝ a ty (0,1))=
    (fderiv ℝ a ty (0,1))*φ ty+a ty*(fderiv ℝ (φ : ℝ × ℝ → ℝ) ty (0,1))
  ring

/-- A genuine distributional product rule on the scalar cylinder. The density
need only have the weak derivative; it is not required to be positive or smooth. -/
theorem scalar_periodic_weak_product (T L : ℝ) (q Q a : ℝ × ℝ → ℝ)
    (hq : HasScalarPeriodicWeakDerivative T L q Q) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t, Function.Periodic (fun y => a (t,y)) L) :
    HasScalarPeriodicWeakDerivative T L (fun ty => a ty*q ty)
      (fun ty => a ty*Q ty+partialY a ty*q ty) := by
  have hd := (smooth_partialY a ha).continuous
  have ia := scalar_periodic_product_integrable T L q a hq.1 ha.continuous
  have iQ := scalar_periodic_product_integrable T L Q a hq.2.1 ha.continuous
  have id := scalar_periodic_product_integrable T L q (partialY a) hq.1 hd
  refine ⟨by simpa only [mul_comm] using ia,
    by simpa only [Pi.add_apply,mul_comm] using! iQ.add id,?_⟩
  intro φ
  have he := hq.2.2 (scalarPeriodicMul L a ha hp φ)
  simp_rw [scalarPeriodicMul_derivative] at he
  have i1 := scalar_periodic_product_integrable T L Q (fun ty => a ty*φ ty)
    hq.2.1 (ha.continuous.mul φ.property.1.continuous)
  have i2 := scalar_periodic_product_integrable T L q (fun ty => partialY a ty*φ ty)
    hq.1 (hd.mul φ.property.1.continuous)
  have i3 := scalar_periodic_product_integrable T L q (fun ty => a ty*scalarPeriodicDerivative L φ ty)
    hq.1 (ha.continuous.mul (scalarPeriodicDerivative_continuous L φ))
  have heR : (∫ ty, q ty*(partialY a ty*φ ty+a ty*scalarPeriodicDerivative L φ ty) ∂activePriceMeasure T L)=
      (∫ ty, q ty*(partialY a ty*φ ty) ∂activePriceMeasure T L)+
      (∫ ty, q ty*(a ty*scalarPeriodicDerivative L φ ty) ∂activePriceMeasure T L) := by
    simp_rw [mul_add]
    exact integral_add i2 i3
  rw [heR] at he
  have heL : (∫ ty, (a ty*Q ty+partialY a ty*q ty)*φ ty ∂activePriceMeasure T L)=
      (∫ ty, Q ty*(a ty*φ ty) ∂activePriceMeasure T L)+
      (∫ ty, q ty*(partialY a ty*φ ty) ∂activePriceMeasure T L) := by
    rw [← integral_add i1 i2]
    apply integral_congr_ae
    exact ae_of_all _ (fun ty => by ring)
  rw [heL]
  have hlast : (∫ ty, (a ty*q ty)*scalarPeriodicDerivative L φ ty ∂activePriceMeasure T L)=
      ∫ ty, q ty*(a ty*scalarPeriodicDerivative L φ ty) ∂activePriceMeasure T L := by
    apply integral_congr_ae
    exact ae_of_all _ (fun ty => by ring)
  rw [hlast]
  change (∫ ty, Q ty*(a ty*φ ty) ∂activePriceMeasure T L)=-_ at he
  linarith

namespace SmoothPeriodicScalarInput

/-- The forward flux a*q has its actual weak first derivative, for the same
constructed q and Q. This is the input to a subsequent parabolic regularity
argument, not a claim that such a bootstrap has already been proved. -/
theorem weakDensity_and_flux_derivatives (d : SmoothPeriodicScalarInput) :
    ∃ Q : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q ∧
      HasScalarPeriodicWeakDerivative d.T d.L (fun ty => d.a ty*d.weakDensity ty)
        (fun ty => d.a ty*Q ty+partialY d.a ty*d.weakDensity ty) ∧
      Integrable (fun ty => (Q ty)^2/d.weakDensity ty) (activePriceMeasure d.T d.L) ∧
      (∀ ty, d.weakDensity ty=0 → Q ty=0) := by
  obtain ⟨Q,hw,hi,hz,_⟩ := d.weakDensity_fisher_regular
  exact ⟨Q,hw,scalar_periodic_weak_product d.T d.L _ Q d.a hw d.smooth_a d.periodic_a,hi,hz⟩

end SmoothPeriodicScalarInput
end
end LSV
