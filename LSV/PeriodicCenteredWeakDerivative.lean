import LSV.PeriodicSpaceTimeTests

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

def periodicShiftedTestDerivative (Lx Ly : ℝ) (v : ℝ × ℝ)
    (R : ℝ × (ℝ × ℝ) → ℝ) :
    periodicSpaceTimeTests Lx Ly →ₗ[ℝ] ((ℝ × (ℝ × ℝ)) → ℝ) where
  toFun φ w := periodicTimeTestDerivative Lx Ly v φ w+R w*φ w
  map_add' φ ψ := by
    funext w
    simp only [map_add,Pi.add_apply]
    change _ + R w*(φ w+ψ w)=_
    ring
  map_smul' c φ := by
    funext w
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    change c*periodicTimeTestDerivative Lx Ly v φ w+R w*(c*φ w)=_
    ring

/-- Centered Riesz representation for actual periodic space-time tests.
The centered dual bound remains explicit ONLY in this generic lemma. -/
theorem periodic_centered_weak_derivative_identification (T Lx Ly : ℝ)
    (p c R : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (hc : Integrable c (activeRectMeasure T Lx Ly))
    (hc0 : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0≤c w)
    (hRp : Integrable (fun w => R w*p w) (activeRectMeasure T Lx Ly))
    (hb : BddAbove (range (fun φ : periodicSpaceTimeTests Lx Ly =>
      -2*(∫ w, p w*periodicTimeTestDerivative Lx Ly v φ w ∂activeRectMeasure T Lx Ly)-
        2*(∫ w, (R w*p w)*φ w ∂activeRectMeasure T Lx Ly)-
        (∫ w, c w*(φ w)^2 ∂activeRectMeasure T Lx Ly)))) :
    ∃ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D v ∧
      Integrable (fun w => (D w-R w*p w)^2/c w) (activeRectMeasure T Lx Ly) ∧
      (∀ w, c w=0 → D w-R w*p w=0) ∧
      (∫ w, (D w-R w*p w)^2/c w ∂activeRectMeasure T Lx Ly)=
        sSup (range (fun φ : periodicSpaceTimeTests Lx Ly =>
          -2*(∫ w, p w*periodicTimeTestDerivative Lx Ly v φ w ∂activeRectMeasure T Lx Ly)-
            2*(∫ w, (R w*p w)*φ w ∂activeRectMeasure T Lx Ly)-
            (∫ w, c w*(φ w)^2 ∂activeRectMeasure T Lx Ly))) := by
  let μ := activeRectMeasure T Lx Ly
  have hi1 (φ : periodicSpaceTimeTests Lx Ly) : Integrable
      (fun w => p w*periodicTimeTestDerivative Lx Ly v φ w) μ :=
    periodicTimeTest_product_integrable T Lx Ly p hp _ (periodicTimeTest_derivative_continuous φ v)
  have hi2 (φ : periodicSpaceTimeTests Lx Ly) : Integrable (fun w => (R w*p w)*φ w) μ :=
    periodicTimeTest_product_integrable T Lx Ly _ hRp _ φ.property.1.continuous
  have hi (φ : periodicSpaceTimeTests Lx Ly) : Integrable
      (fun w => p w*periodicShiftedTestDerivative Lx Ly v R φ w) μ := by
    convert (hi1 φ).add (hi2 φ) using 1
    funext w
    change p w*(periodicTimeTestDerivative Lx Ly v φ w+R w*φ w)=_
    simp only [Pi.add_apply]; ring
  have hs (φ : periodicSpaceTimeTests Lx Ly) :
      (∫ w, p w*periodicShiftedTestDerivative Lx Ly v R φ w ∂μ)=
        (∫ w, p w*periodicTimeTestDerivative Lx Ly v φ w ∂μ)+
          (∫ w, (R w*p w)*φ w ∂μ) := by
    rw [← integral_add (hi1 φ) (hi2 φ)]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => by
      change p w*(periodicTimeTestDerivative Lx Ly v φ w+R w*φ w)=_; ring)
  have heq : (fun φ : periodicSpaceTimeTests Lx Ly =>
      -2*(∫ w, p w*periodicShiftedTestDerivative Lx Ly v R φ w ∂μ)-
        (∫ w, c w*(φ w)^2 ∂μ))=
      (fun φ : periodicSpaceTimeTests Lx Ly =>
      -2*(∫ w, p w*periodicTimeTestDerivative Lx Ly v φ w ∂μ)-
        2*(∫ w, (R w*p w)*φ w ∂μ)-(∫ w, c w*(φ w)^2 ∂μ)) := by
    funext φ; rw [hs]; ring
  obtain ⟨G,hGi,hGe,hG,hzero,he⟩ := distributional_fisher_identification p c
    (periodicTimeTestValue Lx Ly) (periodicShiftedTestDerivative Lx Ly v R)
    hc.aemeasurable hc0 hc (periodicTimeTest_weighted_memLp T Lx Ly c hc hc0)
    hi (by
      change BddAbove (range (fun φ : periodicSpaceTimeTests Lx Ly =>
        -2*(∫ w, p w*periodicShiftedTestDerivative Lx Ly v R φ w ∂μ)-
          (∫ w, c w*(φ w)^2 ∂μ)))
      rw [heq]; exact hb)
  have hform : (fun w => (G w+R w*p w-R w*p w)^2/c w)=(fun w => (G w)^2/c w) := by
    funext w; ring
  refine ⟨fun w => G w+R w*p w,⟨hp,hGi.add hRp,?_⟩,hform.symm ▸ hGe,?_,?_⟩
  · intro φ
    have hGt := periodicTimeTest_product_integrable T Lx Ly G hGi _ φ.property.1.continuous
    have hh := hG φ
    change (∫ w, G w*φ w ∂μ) = -(∫ w, p w*periodicShiftedTestDerivative Lx Ly v R φ w ∂μ) at hh
    rw [hs] at hh
    simp only [add_mul]
    rw [integral_add hGt (hi2 φ),hh]
    ring
  · intro w hw
    simpa only [add_sub_cancel_right] using hzero w hw
  · rw [hform,he]
    change sSup (range (fun φ : periodicSpaceTimeTests Lx Ly =>
        -2*(∫ w, p w*periodicShiftedTestDerivative Lx Ly v R φ w ∂μ)-
          (∫ w, c w*(φ w)^2 ∂μ)))=_
    rw [heq]
end
end LSV
