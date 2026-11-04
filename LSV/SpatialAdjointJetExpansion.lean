import LSV.PeriodicTestSmoothing

open MeasureTheory Set
open scoped ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

def spatialDirectionalPartial (v : ℝ×ℝ) (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  fderiv ℝ f z v

theorem spatialDirectionalPartial_contDiff_one (v : ℝ×ℝ) (f : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (spatialDirectionalPartial v f) :=
  (hf.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).clm_apply contDiff_const

theorem spatialDirectionalPartial_mul (v : ℝ×ℝ) (f g : ℝ×ℝ→ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    spatialDirectionalPartial v (fun z=>f z*g z)=
      fun z=>spatialDirectionalPartial v f z*g z+f z*spatialDirectionalPartial v g z := by
  funext z
  simp only [spatialDirectionalPartial,fderiv_fun_mul (hf z) (hg z),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem spatialDirectionalPartial_add (v : ℝ×ℝ) (f g : ℝ×ℝ→ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    spatialDirectionalPartial v (fun z=>f z+g z)=
      fun z=>spatialDirectionalPartial v f z+spatialDirectionalPartial v g z := by
  funext z
  simp only [spatialDirectionalPartial,fderiv_fun_add (hf z) (hg z),ContinuousLinearMap.add_apply]

/-- The actual second directional product rule only needs C2, rather
than the C-infinity premise of the earlier smooth-test utilities. -/
theorem spatialDirectionalPartial_twice_mul (v w : ℝ×ℝ) (f g : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    spatialDirectionalPartial w (spatialDirectionalPartial v (fun z=>f z*g z))=
      fun z=>spatialDirectionalPartial w (spatialDirectionalPartial v f) z*g z+
        spatialDirectionalPartial v f z*spatialDirectionalPartial w g z+
        spatialDirectionalPartial w f z*spatialDirectionalPartial v g z+
        f z*spatialDirectionalPartial w (spatialDirectionalPartial v g) z := by
  have hfd:=hf.differentiable (by norm_num)
  have hgd:=hg.differentiable (by norm_num)
  have hfvd:=(spatialDirectionalPartial_contDiff_one v f hf).differentiable (by norm_num)
  have hgvd:=(spatialDirectionalPartial_contDiff_one v g hg).differentiable (by norm_num)
  rw [spatialDirectionalPartial_mul v f g hfd hgd,
    spatialDirectionalPartial_add w (fun z=>spatialDirectionalPartial v f z*g z)
      (fun z=>f z*spatialDirectionalPartial v g z) (hfvd.mul hgd) (hfd.mul hgvd),
    spatialDirectionalPartial_mul w (spatialDirectionalPartial v f) g hfvd hgd,
    spatialDirectionalPartial_mul w f (spatialDirectionalPartial v g) hfd hgvd]
  funext z
  dsimp only
  ring

/-- The forward operator with the actual covariance convention:
the mixed covariance has coefficient one, not one half. -/
def spatialAdjointDensity (b : Fin 2→ℝ×ℝ→ℝ) (a : Fin 3→ℝ×ℝ→ℝ)
    (p : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  -partialX (fun y=>b 0 y*p y) z-partialY (fun y=>b 1 y*p y) z+
    partialX (partialX (fun y=>a 0 y*p y)) z/2+
    partialY (partialX (fun y=>a 1 y*p y)) z+
    partialY (partialY (fun y=>a 2 y*p y)) z/2

/-- Coefficients multiplying p, px, py, pxx, pxy and pyy in the
expanded adjoint. Their time dependence is not involved in this identity. -/
def spatialAdjointJetCoefficients (b : Fin 2→ℝ×ℝ→ℝ) (a : Fin 3→ℝ×ℝ→ℝ) :
    Fin 6→ℝ×ℝ→ℝ :=
  ![(fun z=> -partialX (b 0) z-partialY (b 1) z+
      partialX (partialX (a 0)) z/2+partialY (partialX (a 1)) z+
      partialY (partialY (a 2)) z/2),
    (fun z=> -b 0 z+partialX (a 0) z+partialY (a 1) z),
    (fun z=> -b 1 z+partialX (a 1) z+partialY (a 2) z),
    (fun z=>a 0 z/2),a 1,(fun z=>a 2 z/2)]

/-- Genuine differentiation identifies the adjoint with the six-jet
combination needed for the strong temporal freezing estimate. There is
no assumed product rule, source identity or time derivative. -/
theorem spatialAdjointDensity_eq_jet_sum
    (b : Fin 2→ℝ×ℝ→ℝ) (a : Fin 3→ℝ×ℝ→ℝ) (p : ℝ×ℝ→ℝ)
    (hb : ∀i,ContDiff ℝ 2 (b i)) (ha : ∀i,ContDiff ℝ 2 (a i))
    (hp : ContDiff ℝ 2 p) (z : ℝ×ℝ) :
    spatialAdjointDensity b a p z=
      ∑i : Fin 6,spatialAdjointJetCoefficients b a i z*spatialTestJet p i z := by
  have hpd:=hp.differentiable (by norm_num)
  have hx:=congrFun (spatialDirectionalPartial_mul (1,0) (b 0) p
    ((hb 0).differentiable (by norm_num)) hpd) z
  have hy:=congrFun (spatialDirectionalPartial_mul (0,1) (b 1) p
    ((hb 1).differentiable (by norm_num)) hpd) z
  have hxx:=congrFun (spatialDirectionalPartial_twice_mul (1,0) (1,0) (a 0) p (ha 0) hp) z
  have hxy:=congrFun (spatialDirectionalPartial_twice_mul (1,0) (0,1) (a 1) p (ha 1) hp) z
  have hyy:=congrFun (spatialDirectionalPartial_twice_mul (0,1) (0,1) (a 2) p (ha 2) hp) z
  change partialX (fun y=>b 0 y*p y) z=partialX (b 0) z*p z+b 0 z*partialX p z at hx
  change partialY (fun y=>b 1 y*p y) z=partialY (b 1) z*p z+b 1 z*partialY p z at hy
  change partialX (partialX (fun y=>a 0 y*p y)) z=
    partialX (partialX (a 0)) z*p z+partialX (a 0) z*partialX p z+
    partialX (a 0) z*partialX p z+a 0 z*partialX (partialX p) z at hxx
  change partialY (partialX (fun y=>a 1 y*p y)) z=
    partialY (partialX (a 1)) z*p z+partialX (a 1) z*partialY p z+
    partialY (a 1) z*partialX p z+a 1 z*partialY (partialX p) z at hxy
  change partialY (partialY (fun y=>a 2 y*p y)) z=
    partialY (partialY (a 2)) z*p z+partialY (a 2) z*partialY p z+
    partialY (a 2) z*partialY p z+a 2 z*partialY (partialY p) z at hyy
  simp only [spatialAdjointDensity,hx,hy,hxx,hxy,hyy]
  simp [Fin.sum_univ_succ,spatialAdjointJetCoefficients,spatialTestJet]
  <;> ring

end
end LSV
