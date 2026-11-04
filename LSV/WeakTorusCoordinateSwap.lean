import LSV.WeakTorusRootChain

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def torusSpaceTimeSwap : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

@[simp] theorem torusSpaceTimeSwap_apply (w : ℝ × (ℝ × ℝ)) :
    torusSpaceTimeSwap w=(w.1,(w.2.2,w.2.1)) := rfl

@[simp] theorem torusSpaceTimeSwap_involutive (w : ℝ × (ℝ × ℝ)) :
    torusSpaceTimeSwap (torusSpaceTimeSwap w)=w := by simp

theorem torusSpaceTimeSwap_measurePreserving (T Lx Ly : ℝ) :
    MeasurePreserving torusSpaceTimeSwap (activeRectMeasure T Lx Ly)
      (activeRectMeasure T Ly Lx) :=
  (MeasurePreserving.id (activeTimeMeasure T)).prod
    (Measure.measurePreserving_swap (μ:=volume.restrict (Icc 0 Lx))
      (ν:=volume.restrict (Icc 0 Ly)))

def periodicSpaceTimeTestSwap {Lx Ly : ℝ} (φ : periodicSpaceTimeTests Lx Ly) :
    periodicSpaceTimeTests Ly Lx :=
  ⟨fun w => φ (torusSpaceTimeSwap w),φ.property.1.comp torusSpaceTimeSwap.contDiff,
    fun t => ⟨fun y x => (φ.property.2 t).2 y x,fun x y => (φ.property.2 t).1 x y⟩⟩

theorem periodicSpaceTimeTestSwap_derivative {Lx Ly : ℝ}
    (φ : periodicSpaceTimeTests Lx Ly) (v : ℝ × ℝ) (w : ℝ × (ℝ × ℝ)) :
    periodicTimeTestDerivative Ly Lx v (periodicSpaceTimeTestSwap φ) w=
      periodicTimeTestDerivative Lx Ly v.swap φ (torusSpaceTimeSwap w) := by
  have hh := (φ.property.1.differentiable (by simp) (torusSpaceTimeSwap w)).hasFDerivAt.comp w
    torusSpaceTimeSwap.hasFDerivAt
  exact congrArg (fun A : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ => A (0,v)) hh.fderiv

/-- Coordinate transport of the genuine weak derivative, with the measures,
all test functions and their actual derivatives transported together. -/
theorem periodic_weak_derivative_swap (T Lx Ly : ℝ)
    (p D : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D v) :
    HasPeriodicSpaceTimeWeakDerivative T Ly Lx
      (fun w => p (torusSpaceTimeSwap w)) (fun w => D (torusSpaceTimeSwap w)) v.swap := by
  have hm := torusSpaceTimeSwap_measurePreserving T Ly Lx
  refine ⟨hm.integrable_comp_of_integrable hw.1,hm.integrable_comp_of_integrable hw.2.1,?_⟩
  intro φ
  have he := hw.2.2 (periodicSpaceTimeTestSwap φ)
  have hl := hm.integral_comp (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    MeasurableEquiv.prodComm).measurableEmbedding (fun w => D w*periodicSpaceTimeTestSwap φ w)
  have hr := hm.integral_comp (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    MeasurableEquiv.prodComm).measurableEmbedding
      (fun w => p w*periodicTimeTestDerivative Lx Ly v (periodicSpaceTimeTestSwap φ) w)
  simp only [periodicSpaceTimeTestSwap_derivative,Prod.swap_swap,torusSpaceTimeSwap_involutive] at hr
  simp only [periodicSpaceTimeTestSwap,torusSpaceTimeSwap_involutive] at hl
  calc
    _ = ∫ w,D w*periodicSpaceTimeTestSwap φ w ∂activeRectMeasure T Lx Ly := hl
    _ = -(∫ w,p w*periodicTimeTestDerivative Lx Ly v (periodicSpaceTimeTestSwap φ) w
      ∂activeRectMeasure T Lx Ly) := he
    _ = _ := by
      simp only [periodicSpaceTimeTestSwap_derivative]
      exact congrArg Neg.neg hr.symm

/-- The price chain rule follows by exact coordinate transport of the factor
proof, without a second approximation argument or a smooth density premise. -/
theorem periodic_price_root_chain (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ × (ℝ × ℝ) → ℝ) (α : ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (1,0))
    (hp0 : ∀ᵐ w ∂activeRectMeasure T Lx Ly,0≤p w)
    (hzero : ∀ᵐ w ∂activeRectMeasure T Lx Ly,p w=0 → D w=0)
    (hα : 0<α) (hα1 : α<1)
    (hgrad : Integrable (fun w => rootGradient α (p w) (D w))
      (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => (p w)^α)
      (fun w => rootGradient α (p w) (D w)) (1,0) := by
  have hm := torusSpaceTimeSwap_measurePreserving T Ly Lx
  have hs := periodic_weak_derivative_swap T Lx Ly p D (1,0) hw
  have hc := periodic_factor_root_chain T Ly Lx hLy hLx
    (fun w => p (torusSpaceTimeSwap w)) (fun w => D (torusSpaceTimeSwap w)) α hs
    (hm.quasiMeasurePreserving.ae hp0) (hm.quasiMeasurePreserving.ae hzero) hα hα1
    (hm.integrable_comp_of_integrable hgrad)
  have hh := periodic_weak_derivative_swap T Ly Lx _ _ (0,1) hc
  simpa only [torusSpaceTimeSwap_involutive,Prod.swap_prod_mk] using hh

end
end LSV
