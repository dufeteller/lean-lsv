import LSV.Classical.OriginalTimewiseMomentBudgets

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

private theorem shifted_space_derivative (F : CoefficientSpace→ℝ) (hF : ContDiff ℝ ∞ F)
    (c z v : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ=>F (t,w-c)) z v=fderiv ℝ F (t,z-c) (0,v) := by
  have hh := ((hF.differentiable (by simp) (t,z-c)).hasFDerivAt).comp z
    ((hasFDerivAt_const (𝕜:=ℝ) t z).prodMk ((hasFDerivAt_id z).sub_const c))
  have he := congrArg (fun f : (ℝ × ℝ)→L[ℝ]ℝ=>f v) hh.fderiv
  simpa [Function.comp_def] using he

private theorem exp_log_direction (F : ℝ × ℝ→ℝ) (hF : ContDiff ℝ ∞ F)
    (z v : ℝ × ℝ) :
    fderiv ℝ (fun w=>Real.exp (F w)) z v/Real.exp (F z)=fderiv ℝ F z v := by
  have hh := ((hF.differentiable (by simp) z).hasFDerivAt.exp).fderiv
  rw [hh]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [Real.exp_ne_zero]

namespace OriginalLSVCoefficientValues

/-- Exactly the spatial derivatives used in the book's G0 branch. There is
no derivative of b, no price derivative of rho, and no time derivative. -/
structure ClassicalSourceDerivatives (d : OriginalLSVCoefficientValues) where
  etaY : ℝ × ℝ→ℝ
  ellX : CoefficientSpace→ℝ
  ellY : CoefficientSpace→ℝ
  rhoY : CoefficientSpace→ℝ
  etaY_measurable : Measurable etaY
  ellX_measurable : Measurable ellX
  ellY_measurable : Measurable ellY
  rhoY_measurable : Measurable rhoY
  etaY_growth : ∀ e>0,∃C:ℝ,0≤C ∧ ∀ᵐz ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},
    |etaY z|≤C*Real.exp (e*z.2^2)
  ellX_growth : ∀ e>0,∃C:ℝ,0≤C ∧ ∀ᵐz ∂volume.restrict {z : CoefficientSpace | z.1∈Icc 0 d.T},
    |ellX z|≤C*Real.exp (e*z.2.2^2)
  ellY_growth : ∀ e>0,∃C:ℝ,0≤C ∧ ∀ᵐz ∂volume.restrict {z : CoefficientSpace | z.1∈Icc 0 d.T},
    |ellY z|≤C*Real.exp (e*z.2.2^2)
  rhoY_growth : ∀ e>0,∃C:ℝ,0≤C ∧ ∀ᵐz ∂volume.restrict {z : CoefficientSpace | z.1∈Icc 0 d.T},
    |rhoY z|≤C*Real.exp (e*z.2.2^2)
  etaY_weak : ∀ᵐt ∂volume.restrict (Icc 0 d.T),
    HasWeakScalarDerivative (fun y=>d.eta (t,y)) (fun y=>etaY (t,y))
  ellX_weak : ∀ᵐt ∂volume.restrict (Icc 0 d.T),
    HasWeakDirectionalDerivative (fun z=>d.ell (t,z)) (fun z=>ellX (t,z)) (1,0)
  ellY_weak : ∀ᵐt ∂volume.restrict (Icc 0 d.T),
    HasWeakDirectionalDerivative (fun z=>d.ell (t,z)) (fun z=>ellY (t,z)) (0,1)
  rhoY_weak : ∀ᵐt ∂volume.restrict (Icc 0 d.T),
    HasWeakDirectionalDerivative (fun z=>d.rho (t,z)) (fun z=>rhoY (t,z)) (0,1)

def classicalEtaYField (d : OriginalLSVCoefficientValues) (n : ℕ) (w : CoefficientSpace) : ℝ :=
  deriv (d.rectangleCoefficients n w.1).eta w.2.2

def classicalLogField (d : OriginalLSVCoefficientValues) (v : ℝ × ℝ) (n : ℕ)
    (w : CoefficientSpace) : ℝ :=
  fderiv ℝ (d.rectangleCoefficients n w.1).V w.2 v/(d.rectangleCoefficients n w.1).V w.2

def classicalRhoYField (d : OriginalLSVCoefficientValues) (n : ℕ) (w : CoefficientSpace) : ℝ :=
  partialY (d.rectangleCoefficients n w.1).rho w.2

theorem classical_log_field_identification (d : OriginalLSVCoefficientValues)
    (n : ℕ) (v : ℝ × ℝ) (w : CoefficientSpace) :
    d.classicalLogField v n w=fderiv ℝ (originalLogVarianceApproximation d.T n d.ell)
      (w.1,(w.2.1-driftTorusRadius n,w.2.2-driftTorusRadius n)) (0,v) := by
  let F:=originalLogVarianceApproximation d.T n d.ell
  have hF : ContDiff ℝ ∞ F := (originalLogVarianceApproximation_properties d.T d.ell
    d.ell_measurable d.ell_subquadratic).1 n
  let c : ℝ × ℝ := (driftTorusRadius n,driftTorusRadius n)
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ=>F (w.1,z-c)) :=
    hF.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  change fderiv ℝ (d.rectangleCoefficients n w.1).V w.2 v/(d.rectangleCoefficients n w.1).V w.2=_
  rw [(d.rectangleCoefficients_identification n w.1).2.2.2.1]
  change fderiv ℝ (fun z=>Real.exp (F (w.1,z-c))) w.2 v/Real.exp (F (w.1,w.2-c))=_
  rw [exp_log_direction _ hs,shifted_space_derivative F hF c w.2 v w.1]
  rfl

theorem classical_etaY_growth (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives) :
    d.HasClassicalGrowth d.classicalEtaYField := by
  obtain hb := originalDiffusionApproximation_global_derivative_growth d.T d.etaMax d.etaMax_pos
    d.eta h.etaY d.eta_measurable h.etaY_measurable d.eta_bounds h.etaY_growth h.etaY_weak
  intro e he
  obtain ⟨C,hC,hb⟩:=hb e he
  refine ⟨C,hC,?_⟩
  intro n t x y ht hx hy
  unfold classicalEtaYField
  rw [(d.rectangleCoefficients_identification n t).2.1]
  change |deriv (fun z=>originalDiffusionApproximation d.T d.etaMax n d.eta
    (t,z-driftTorusRadius n)) y|≤_
  rw [deriv_comp_sub_const (fun z=>originalDiffusionApproximation d.T d.etaMax n d.eta (t,z))
    (driftTorusRadius n) y]
  exact hb n t (y-driftTorusRadius n)

theorem classical_log_growth (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives) :
    d.HasClassicalGrowth (d.classicalLogField (1,0)) ∧
      d.HasClassicalGrowth (d.classicalLogField (0,1)) := by
  have hx := (originalLogVarianceApproximation_derivative_properties d.T d.ell h.ellX
    d.ell_measurable h.ellX_measurable d.ell_subquadratic h.ellX_growth (1,0) h.ellX_weak).1
  have hy := (originalLogVarianceApproximation_derivative_properties d.T d.ell h.ellY
    d.ell_measurable h.ellY_measurable d.ell_subquadratic h.ellY_growth (0,1) h.ellY_weak).1
  constructor
  · intro e he
    obtain ⟨C,hC,hb⟩:=hx e he
    refine ⟨C,hC,?_⟩
    intro n t x y ht hxx hyy
    rw [d.classical_log_field_identification]
    exact hb n (t,(x-driftTorusRadius n,y-driftTorusRadius n))
  · intro e he
    obtain ⟨C,hC,hb⟩:=hy e he
    refine ⟨C,hC,?_⟩
    intro n t x y ht hxx hyy
    rw [d.classical_log_field_identification]
    exact hb n (t,(x-driftTorusRadius n,y-driftTorusRadius n))

theorem classical_rhoY_growth (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives) :
    d.HasClassicalGrowth d.classicalRhoYField := by
  have hp := originalCorrelationApproximation_properties d.T d.rhoStar d.rhoStar_nonneg d.rho h.rhoY
    d.rho_measurable h.rhoY_measurable d.rho_bound h.rhoY_growth h.rhoY_weak
  intro e he
  obtain ⟨C,hC,hb⟩:=hp.2.2.2.2.1 e he
  refine ⟨C,hC,?_⟩
  intro n t x y ht hx hy
  unfold classicalRhoYField partialY
  rw [(d.rectangleCoefficients_identification n t).2.2.2.2]
  change |fderiv ℝ (fun z : ℝ × ℝ=>originalCorrelationApproximation d.T n d.rho
    (t,z-(driftTorusRadius n,driftTorusRadius n))) (x,y) (0,1)|≤_
  rw [shifted_space_derivative _ (hp.1 n)]
  exact hb n (t,(x-driftTorusRadius n,y-driftTorusRadius n))

end OriginalLSVCoefficientValues
end
end LSV
