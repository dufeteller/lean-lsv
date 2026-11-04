import LSV.Classical.OriginalUniformRootGradients
import LSV.Classical.ActualRawDerivativeTimeBudget

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Uniform Lr(time;W1,1(space)) derivative bounds for the SAME original
periodic family. The raw derivative fields are genuine distributional fields,
chosen before the exponent and the positive-time interval. Together with
`periodicEntropyFamily_uniform_root_gradients` this supplies both Sobolev
bounds in the fundamental real-factor construction. -/
theorem periodicEntropyFamily_uniform_raw_gradients
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ × ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
    let G:=F.weakGradientFamily
    ∀ rExp : ℝ,1 < rExp → rExp < 2 → ∀ δ : ℝ,0<δ → δ<d.T →
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      let p:=fun w=>(F.limit n).density w
      let Dx:=G.price n
      let Dy:=(F.dissipation n).Dy
      HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly p Dx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly p Dy (0,1) ∧
      (∫ t in δ..d.T,∫ z,|(p (t,z))^(1/rExp)|^rExp
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)=d.T-δ ∧
      IntegrableOn (fun t=>(∫ z,|Dx (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)^rExp)
        (Ioc δ d.T) ∧
      IntegrableOn (fun t=>(∫ z,|Dy (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)^rExp)
        (Ioc δ d.T) ∧
      (∫ t in δ..d.T,(∫ z,|Dx (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)^rExp)≤C ∧
      (∫ t in δ..d.T,(∫ z,|Dy (t,z)| ∂rectangleMeasure g.initial.Lx g.initial.Ly)^rExp)≤C := by
  intro F G rExp hr hr2 δ hδ hδT
  obtain ⟨C,hC,hgrad⟩ := d.periodicEntropyFamily_uniform_root_gradients
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec rExp hr hr2 δ hδ hδT
  refine ⟨rExp^rExp*C,mul_nonneg (Real.rpow_nonneg (by linarith) _) hC,?_⟩
  intro n
  dsimp only
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let S:=F.systems n
  let L:=F.limit n
  let r:=F.dissipation n
  obtain ⟨_,hDx,hDy,_,_,hbx,hby⟩ := hgrad n
  have hX := S.actual_raw_derivative_mixed_budget hg L (G.price n) (1,0) (G.weak_price n)
    (G.zero_price n) rExp hr hDx δ hδ hδT
  have hY := S.actual_raw_derivative_mixed_budget hg L r.Dy (0,1) r.wy r.zy
    rExp hr hDy δ hδ hδT
  refine ⟨G.weak_price n,r.wy,S.actual_root_integral_time hg L rExp (by linarith) δ hδ hδT,
    hX.1,hY.1,?_,?_⟩
  · exact hX.2.trans (mul_le_mul_of_nonneg_left hbx (Real.rpow_nonneg (by linarith) _))
  · exact hY.2.trans (mul_le_mul_of_nonneg_left hby (Real.rpow_nonneg (by linarith) _))

end OriginalLSVCoefficientValues
end
end LSV
