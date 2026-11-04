import LSV.Classical.OriginalPeriodicEntropyFamily
import LSV.Classical.OriginalRootMomentBudgets
import LSV.Classical.ActualWeakRootTimeEstimates

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Raw weak price derivatives of one fixed periodic family. The finite-torus
Fisher budget is used only to construct these fields; the uniform estimates
below do not use this budget. Fields are chosen before delta and the exponent. -/
structure PeriodicWeakGradientFamily {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {lam : ℝ} {hlam : 0≤lam} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
    (F : d.PeriodicEntropyFamily hT lam hlam μ₀) where
  price : ℕ → ℝ × (ℝ × ℝ) → ℝ
  weak_price : ∀ n,let g:=d.classicalScalarCurve hT n lam hlam μ₀
    HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly (F.limit n).density (price n) (1,0)
  zero_price : ∀ n w,(F.limit n).density w=0 → price n w=0
  fisher : ∀ n,let g:=d.classicalScalarCurve hT n lam hlam μ₀
    Integrable (fun w=>(price n w)^2/(F.limit n).density w)
      (activeRectMeasure d.T g.initial.Lx g.initial.Ly)
  roots : ∀ n rExp,1 < rExp → rExp < 2 → 
    let g:=d.classicalScalarCurve hT n lam hlam μ₀
    MemLp (fun w=>rootGradient (1/rExp) ((F.limit n).density w) (price n w))
      (ENNReal.ofReal rExp) (activeRectMeasure d.T g.initial.Lx g.initial.Ly) ∧
    HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly
      (fun w=>((F.limit n).density w)^(1/rExp))
      (fun w=>rootGradient (1/rExp) ((F.limit n).density w) (price n w)) (1,0)

/-- All fields are constructed from the actual finite-system limits, with
no weak derivative or estimate assumed of the limiting joint density. -/
theorem PeriodicEntropyFamily.weakGradientFamily_nonempty {d : OriginalLSVCoefficientValues}
    {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
    (F : d.PeriodicEntropyFamily hT lam hlam μ₀) : Nonempty (PeriodicWeakGradientFamily F) := by
  have hex (n : ℕ) := (F.systems n).actual_raw_price_derivative_and_roots (F.limit n)
  choose D hw hz hD2 hroots using hex
  exact ⟨⟨D,hw,hz,hD2,hroots⟩⟩

/-- Fix the same price derivative for all positive-time intervals and roots. -/
def PeriodicEntropyFamily.weakGradientFamily {d : OriginalLSVCoefficientValues}
    {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
    (F : d.PeriodicEntropyFamily hT lam hlam μ₀) : PeriodicWeakGradientFamily F :=
  Classical.choice F.weakGradientFamily_nonempty

/-- Uniform root-gradient budgets on the actual expanding tori. The density,
its weak price derivative and its represented factor derivative are selected
once, before delta and r. The only input assumptions are the original
coefficient and initial Gaussian-factor hypotheses. No initial price moment,
positive lower bound for the joint density, or uniform torus Fisher budget
is supplied. This concerns periodic weak derivatives, not derivatives of
zero extensions across the cell boundary. -/
theorem periodicEntropyFamily_uniform_root_gradients
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ × ℝ → ℝ)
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
      let Dx:=fun w=>rootGradient (1/rExp) (p w) (G.price n w)
      let Dy:=(F.dissipation n).factorRootDerivative rExp
      MemLp (fun w=>(p w)^(1/rExp)) (ENNReal.ofReal rExp)
        (activeRectMeasure d.T g.initial.Lx g.initial.Ly) ∧
      MemLp Dx (ENNReal.ofReal rExp) (activeRectMeasure d.T g.initial.Lx g.initial.Ly) ∧
      MemLp Dy (ENNReal.ofReal rExp) (activeRectMeasure d.T g.initial.Lx g.initial.Ly) ∧
      HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly (fun w=>(p w)^(1/rExp)) Dx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly (fun w=>(p w)^(1/rExp)) Dy (0,1) ∧
      (∫ t in δ..d.T,∫ z,|Dx (t,z)|^rExp ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤C ∧
      (∫ t in δ..d.T,∫ z,|Dy (t,z)|^rExp ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤C := by
  intro F G rExp hr hr2 δ hδ hδT
  obtain ⟨Qy,hQy,hMy⟩ := d.classical_actual_uniform_root_factor_moment hT lam hlam μ₀ hi₀ rExp hr hr2
  obtain ⟨Qx,hQx,hMx⟩ := d.classical_actual_uniform_root_price_moment hT lam hlam μ₀ hi₀ rExp hr hr2
  obtain ⟨J,hJ,hscore⟩ := d.classical_actual_uniform_root_score hT K rExp hK (by linarith)
    D DD hDm hDDm hb hsec δ hδ
  obtain ⟨C0,U,B,hC0,hU,hB,henergy⟩ := d.periodicEntropyFamily_uniform_entropy
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec δ hδ hδT
  obtain ⟨_,_,hval,_,_⟩ := originalLocalVarianceApproximation_properties
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD
    d.a_measurable hDm hDDm d.a_bounds hb hsec
  let Cx := (1/rExp)^rExp*(3:ℝ)^rExp*(J*(d.T-δ)+2*Qx^(1-rExp/2)*(d.T-δ+B/d.amin))
  let Cy := (1/rExp)^rExp*Qy^(1-rExp/2)*(d.T-δ+B)
  have hamin : 0<d.amin := d.amin_pos
  have hCx : 0≤Cx := by dsimp [Cx]; positivity
  have hCy : 0≤Cy := by dsimp [Cy]; positivity
  refine ⟨Cx+Cy,add_nonneg hCx hCy,?_⟩
  intro n
  dsimp only
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let S:=F.systems n
  let L:=F.limit n
  let r:=F.dissipation n
  have ha : ∀ t∈Icc 0 g.T,∀ x,d.amin≤g.a (t,x) := by
    intro t _ x
    have hc := (d.scalarWeakInput_identification hT n lam hlam.le μ₀).1
    change d.amin≤(d.scalarWeakInput hT n lam hlam.le μ₀).a (t,x)
    rw [hc]
    exact (hval n (t,x-driftTorusRadius n)).1
  obtain ⟨H,hterminal,_,_,_,_,_,_,_,hEn⟩ := henergy n
  have hfx := G.roots n rExp hr hr2
  have hfy := r.actual_weak_factor_root hg rExp hr hr2
  have hbX := r.actual_weak_price_root_time_estimate hg (G.price n) (G.weak_price n)
    (G.zero_price n) (G.fisher n) rExp hr hr2 d.amin d.amin_pos ha
    δ Qx J B hδ hδT hQx (hMx n S L) (hscore n lam hlam.le μ₀ S) hEn
  have hbY := r.actual_weak_factor_root_time_estimate hg rExp hr hr2
    δ Qy B hδ hδT hQy (hMy n S L r) hEn
  exact ⟨hfy.1,hfx.1,hfy.2.1,hfx.2,hfy.2.2,
    hbX.trans (le_add_of_nonneg_right hCy),hbY.trans (le_add_of_nonneg_left hCx)⟩

end OriginalLSVCoefficientValues
end
end LSV
