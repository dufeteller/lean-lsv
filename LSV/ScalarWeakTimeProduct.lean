import LSV.ScalarAllOrdersParabolic

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalar_periodic_weak_time_add (T L : ℝ) (f F g G : ℝ × ℝ → ℝ)
    (hf : HasScalarPeriodicWeakTimeDerivative T L f F)
    (hg : HasScalarPeriodicWeakTimeDerivative T L g G) :
    HasScalarPeriodicWeakTimeDerivative T L (fun tx => f tx+g tx) (fun tx => F tx+G tx) := by
  refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
  intro φ h0 hT
  simp only [add_mul]
  rw [integral_add (scalar_periodic_product_integrable T L F _ hf.2.1 φ.property.1.continuous)
      (scalar_periodic_product_integrable T L G _ hg.2.1 φ.property.1.continuous),
    integral_add (scalar_periodic_product_integrable T L f _ hf.1 (smooth_partialX _ φ.property.1).continuous)
      (scalar_periodic_product_integrable T L g _ hg.1 (smooth_partialX _ φ.property.1).continuous),
    hf.2.2 φ h0 hT,hg.2.2 φ h0 hT]
  ring

theorem scalarPeriodicMul_time_derivative (L : ℝ) (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t, Function.Periodic (fun x => a (t,x)) L) (φ : scalarPeriodicTests L) (tx : ℝ × ℝ) :
    partialX (scalarPeriodicMul L a ha hp φ : ℝ × ℝ → ℝ) tx=
      partialX a tx*φ tx+a tx*partialX (φ : ℝ × ℝ → ℝ) tx := by
  have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (1,0))
    (((ha.differentiable (by simp) tx).hasFDerivAt.mul
      (φ.property.1.differentiable (by simp) tx).hasFDerivAt).fderiv)
  change fderiv ℝ (fun z => a z*φ z) tx (1,0)=
    a tx*(fderiv ℝ (φ : ℝ × ℝ → ℝ) tx (1,0))+φ tx*(fderiv ℝ a tx (1,0)) at he
  change fderiv ℝ (fun z => a z*φ z) tx (1,0)=_
  rw [he]
  change a tx*(fderiv ℝ (φ : ℝ × ℝ → ℝ) tx (1,0))+φ tx*(fderiv ℝ a tx (1,0))=
    (fderiv ℝ a tx (1,0))*φ tx+a tx*(fderiv ℝ (φ : ℝ × ℝ → ℝ) tx (1,0))
  ring

/-- Multiplication by a smooth periodic coefficient in the time weak
derivative identity. Temporal boundary conditions belong to the TESTS only. -/
theorem scalar_periodic_weak_time_product (T L : ℝ) (q Q a : ℝ × ℝ → ℝ)
    (hq : HasScalarPeriodicWeakTimeDerivative T L q Q) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t, Function.Periodic (fun x => a (t,x)) L) :
    HasScalarPeriodicWeakTimeDerivative T L (fun tx => a tx*q tx)
      (fun tx => a tx*Q tx+partialX a tx*q tx) := by
  have hd := (smooth_partialX a ha).continuous
  have ia := scalar_periodic_product_integrable T L q a hq.1 ha.continuous
  have iQ := scalar_periodic_product_integrable T L Q a hq.2.1 ha.continuous
  have id := scalar_periodic_product_integrable T L q (partialX a) hq.1 hd
  refine ⟨by simpa only [mul_comm] using ia,
    by simpa only [Pi.add_apply,mul_comm] using! iQ.add id,?_⟩
  intro φ h0 hT
  have he := hq.2.2 (scalarPeriodicMul L a ha hp φ)
    (by intro x; change a (0,x)*φ (0,x)=0; rw [h0,mul_zero])
    (by intro x; change a (T,x)*φ (T,x)=0; rw [hT,mul_zero])
  simp_rw [scalarPeriodicMul_time_derivative] at he
  have i1 := scalar_periodic_product_integrable T L Q (fun tx => a tx*φ tx)
    hq.2.1 (ha.continuous.mul φ.property.1.continuous)
  have i2 := scalar_periodic_product_integrable T L q (fun tx => partialX a tx*φ tx)
    hq.1 (hd.mul φ.property.1.continuous)
  have i3 := scalar_periodic_product_integrable T L q (fun tx => a tx*partialX (φ : ℝ × ℝ → ℝ) tx)
    hq.1 (ha.continuous.mul (smooth_partialX _ φ.property.1).continuous)
  have heR : (∫ tx, q tx*(partialX a tx*φ tx+a tx*partialX (φ : ℝ × ℝ → ℝ) tx) ∂activePriceMeasure T L)=
      (∫ tx, q tx*(partialX a tx*φ tx) ∂activePriceMeasure T L)+
      (∫ tx, q tx*(a tx*partialX (φ : ℝ × ℝ → ℝ) tx) ∂activePriceMeasure T L) := by
    simp_rw [mul_add]
    exact integral_add i2 i3
  rw [heR] at he
  have heL : (∫ tx, (a tx*Q tx+partialX a tx*q tx)*φ tx ∂activePriceMeasure T L)=
      (∫ tx, Q tx*(a tx*φ tx) ∂activePriceMeasure T L)+
      (∫ tx, q tx*(partialX a tx*φ tx) ∂activePriceMeasure T L) := by
    rw [← integral_add i1 i2]
    apply integral_congr_ae
    exact ae_of_all _ (fun tx => by ring)
  rw [heL]
  have hlast : (∫ tx, (a tx*q tx)*partialX (φ : ℝ × ℝ → ℝ) tx ∂activePriceMeasure T L)=
      ∫ tx, q tx*(a tx*partialX (φ : ℝ × ℝ → ℝ) tx) ∂activePriceMeasure T L := by
    apply integral_congr_ae
    exact ae_of_all _ (fun tx => by ring)
  rw [hlast]
  change (∫ tx, Q tx*(a tx*φ tx) ∂activePriceMeasure T L)=-_ at he
  linarith

end
end LSV
