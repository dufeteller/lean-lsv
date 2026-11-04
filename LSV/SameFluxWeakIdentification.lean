import LSV.WeakRootWeightedProducts

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- Fixed-approximation closure for any weak derivative of the actual flux.
The product and quotient formulas are consequences of the root budgets;
no direct derivative formula, positive density, or uniform lower bound on M
is assumed. The high moments remain fixed-approximation estimates, not new
hypotheses on the unified theorem's limiting density. -/
theorem actual_same_flux_weak_identification
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ) (a : (ℝ × ℝ) → ℝ)
    (r t h k : ℝ) (hrt : r.HolderConjugate t) (hhk : h.HolderConjugate k)
    (hpi : Integrable p volume) (hDi : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0))
    (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hVxm : AEStronglyMeasurable Vx volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q)
    (hq0 : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x))
    (hq : ScalarLocallyPositive q)
    (hS2 : Integrable (fun x => q x*(S x)^2) volume)
    (hVh : Integrable (fun z => p z*|V z|^h) volume)
    (hSk : Integrable (fun x => q x*|S x|^k) volume)
    (hroot : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume)
    (hVt : Integrable (fun z => p z*|V z|^t) volume)
    (hwt : Integrable (fun z => p z*|V z/actualConditionalMoment p V q z.1|^t) volume)
    (hwh : Integrable (fun z => p z*(V z/actualConditionalMoment p V q z.1)^h) volume)
    (hLk : Integrable (fun z => p z*|Vx z/V z|^(2*k)) volume)
    (H : (ℝ × ℝ) → ℝ)
    (hH : HasWeakDirectionalDerivative (actualCalibratedFlux p V q) H (1,0)) :
    H =ᵐ[volume] actualFluxDerivative p D V Vx q S ∧
    HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x*actualCenterShift p D V Vx S x) ∧
    (∀ᵐ z ∂volume,
      H z-(S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z =
        actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1) ∧
      a z*(H z-(S z.1+Vx z/V z-actualVarianceLogMean p V Vx z.1)*actualCalibratedFlux p V q z)^2/
          actualCalibratedFlux p V q z =
        a z*actualCalibratedFlux p V q z*(D z/p z-S z.1-actualCenteredMean p D V S z.1)^2) := by
  obtain ⟨hM,hF,_,_⟩ := actual_weak_connection_from_root_budgets
    p D V Vx q S a r t h k hrt hhk hpi hDi hp0 hV0 hp hV hVp hVxp hVxm
    hm hq0 hqs hq hS2 hVh hSk hroot hVt hwt hwh hLk
  exact ⟨actual_variational_flux_derivative_identification p D V Vx H q S hF hH,
    hM, actual_variational_centered_score_ae p D V Vx H q S a
      hpi hDi hp0 hV0 hVp hp hm hq0 hF hH⟩

end
end LSV
