import LSV.ExponentialResidualIdentification

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace TorusLSVData

/-- Continuity of the actual residual, before any algebraic solution exists. -/
theorem stepResidual_continuous (d : TorusLSVData) (pOld : ℝ × ℝ → ℝ)
    (hpOld : Continuous pOld) (τ : ℝ) : Continuous (d.stepResidual pOld τ) :=
  ((d.sp.continuous.sub hpOld).div_const τ).sub d.smooth_operator.continuous

/-- Exact pairing with the entropy variable for the actual time-step residual. -/
theorem stepResidual_entropy_pairing (d : TorusLSVData) (pOld : ℝ × ℝ → ℝ)
    (hpOld : Continuous pOld) (τ : ℝ) :
    rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*d.zeta (x,y)) =
      rectIntegral d.Lx d.Ly (fun x y => (d.p (x,y)-pOld (x,y))*d.zeta (x,y))/τ-
      rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y)) := by
  let I := rectFunctional d.Lx d.Ly
  let f : C(ℝ × ℝ,ℝ) := ⟨fun w => (d.p w-pOld w)*d.zeta w,
    (d.sp.continuous.sub hpOld).mul d.smooth_zeta.continuous⟩
  let g : C(ℝ × ℝ,ℝ) := ⟨fun w => d.zeta w*d.operator w,
    d.smooth_zeta.continuous.mul d.smooth_operator.continuous⟩
  have he : rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*d.zeta (x,y)) =
      I ((τ⁻¹ : ℝ) • f-g) := by
    congr 1
    funext x y
    change ((d.p (x,y)-pOld (x,y))/τ-d.operator (x,y))*d.zeta (x,y) =
      τ⁻¹*((d.p (x,y)-pOld (x,y))*d.zeta (x,y))-d.zeta (x,y)*d.operator (x,y)
    ring
  rw [he,map_sub,map_smul]
  change τ⁻¹*rectIntegral d.Lx d.Ly (fun x y => (d.p (x,y)-pOld (x,y))*d.zeta (x,y))-
      rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y)) = _
  ring

/-- Entropy coercivity of the actual residual. There is no root or
joint solution among the premises: this holds at every candidate density. -/
theorem stepResidual_entropy_bound (dOld d : TorusLSVData)
    (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly) (τ ρstar : ℝ) (hτ : 0 < τ)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1) :
    (d.conditionalEntropy-dOld.conditionalEntropy)/τ+(1-ρstar)*d.dissipation/8-
      (2*d.sourceH+d.sourceJ/2+d.sourceHx/2)/(1-ρstar) ≤
      rectIntegral d.Lx d.Ly (fun x y => d.stepResidual dOld.p τ (x,y)*d.zeta (x,y)) := by
  have hc := torus_entropy_step dOld d hLx hLy
  have ht := div_le_div_of_nonneg_right hc hτ.le
  have hs := d.centered_entropy_inequality ρstar hρ hρstar
  rw [d.stepResidual_entropy_pairing dOld.p dOld.sp.continuous τ]
  dsimp [conditionalEntropy] at *
  linarith

/-- The entropy's lower bound supplies the uniform lower radial estimate
used BEFORE Brouwer. The scalar mass is the actual prescribed mass, so
this term is independent of the finite entropy potential. -/
theorem stepResidual_radial_lower (dOld d : TorusLSVData)
    (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly) (τ ρstar : ℝ) (hτ : 0 < τ)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1) :
    -(dOld.conditionalEntropy+(∫ x in Icc 0 d.Lx, d.q x)*Real.log d.Ly)/τ+
      (1-ρstar)*d.dissipation/8-(2*d.sourceH+d.sourceJ/2+d.sourceHx/2)/(1-ρstar) ≤
      rectIntegral d.Lx d.Ly (fun x y => d.stepResidual dOld.p τ (x,y)*d.zeta (x,y)) := by
  have he := d.shiftedConditionalEntropy_nonnegative
  have he' : -(dOld.conditionalEntropy+(∫ x in Icc 0 d.Lx, d.q x)*Real.log d.Ly) ≤
      d.conditionalEntropy-dOld.conditionalEntropy := by
    dsimp [shiftedConditionalEntropy] at he
    linarith
  have ht := div_le_div_of_nonneg_right he' hτ.le
  have hr := stepResidual_entropy_bound dOld d hLx hLy τ ρstar hτ hρ hρstar
  linarith

/-- A scalar gauge is annihilated by the DERIVED zero residual marginal. -/
theorem stepResidual_gauge_pairing (d : TorusLSVData) (pOld z : ℝ × ℝ → ℝ)
    (c : ℝ → ℝ) (hpOld : Continuous pOld) (hz : Continuous z) (hc : Continuous c) (τ : ℝ)
    (hscalar : ∀ x, (d.q x-marginal d.Ly pOld x)/τ=scalarForward d.a d.q x)
    (hgauge : ∀ w, z w=d.zeta w+c w.1) :
    rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*z (x,y)) =
      rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*d.zeta (x,y)) := by
  have hR := d.stepResidual_continuous pOld hpOld τ
  have he : (fun x y => d.stepResidual pOld τ (x,y)*z (x,y)) =
      (fun x y => d.stepResidual pOld τ (x,y)*d.zeta (x,y)+d.stepResidual pOld τ (x,y)*c x) := by
    funext x y
    rw [hgauge]
    ring
  rw [he,rectIntegral_add d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*d.zeta (x,y))
    (fun x y => d.stepResidual pOld τ (x,y)*c x) (hR.mul d.smooth_zeta.continuous)
    (hR.mul (hc.comp continuous_fst)),d.stepResidual_annihilates_scalar pOld hpOld τ hscalar c,add_zero]
end TorusLSVData
end
end LSV
