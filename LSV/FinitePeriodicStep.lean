import LSV.FiniteOutwardZero

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace PeriodicLSVCoefficients
variable {ι : Type*} [Fintype ι]

/-- Existence of an ACTUAL finite periodic implicit step, from primitive
smooth torus coefficients, an independently supplied scalar implicit step,
and the chosen independent finite family. The nonlinear residual and all
analytic/topological existence estimates are derived, not premises. -/
theorem finite_periodic_step_exists (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ κ ρstar : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hind : FiniteBasisIndependentOnRectangle d.Lx d.Ly B) :
    ∃ c : ι → ℝ, d.penalizedFiniteResidual q dOld.p τ κ B c=0 := by
  obtain ⟨hcont,R,hR,hout⟩ := d.penalizedFiniteResidual_outward_sphere dOld hLx hLy q τ κ ρstar hτ hκ
    hq hpq hpqper hscalar hρ hρstar B hB hBper hind
  obtain ⟨c,_,hc⟩ := finite_outward_sphere_zero _ hcont R hR hout
  exact ⟨c,hc⟩

/-- Every zero of the true finite system satisfies the one-step entropy
inequality, with the actual H4 penalty and actual LSV dissipation. -/
theorem finite_periodic_step_entropy (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ κ ρstar : ℝ) (hτ : 0 < τ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (c : ι → ℝ) (hzero : d.penalizedFiniteResidual q dOld.p τ κ B c=0) :
    let e := d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
      (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c);
    e.conditionalEntropy-dOld.conditionalEntropy+τ*κ*h4Energy d.Lx d.Ly (finiteEntropyPotential B c)+
      τ*(1-ρstar)*e.dissipation/8 ≤ τ*(2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar) := by
  let z := finiteEntropyPotential B c
  let hz := finiteEntropyPotential_smooth B hB c
  let hpz := finiteEntropyPotential_periodic d.Lx d.Ly B hBper c
  let e := d.densityData q z hq hpq hpqper hz hpz
  have hscalar' : ∀ x, (e.q x-marginal e.Ly dOld.p x)/τ=scalarForward e.a e.q x := by
    have heq : e.q=q := d.densityData_marginal q z hq hpq hpqper hz hpz
    have hOldq : marginal e.Ly dOld.p=dOld.q := by
      change marginal d.Ly dOld.p=dOld.q
      rw [← hLy]
      rfl
    rw [heq,hOldq]
    exact hscalar
  have hlog : Continuous (fun x => Real.log (expPartition d.Ly z x)) :=
    (expPartition_smooth d.Ly z hz).continuous.log
      (fun x => ne_of_gt (expPartition_pos d.Ly d.hLy z hz.continuous x))
  have hgauge := e.stepResidual_gauge_pairing dOld.p z (fun x => Real.log (expPartition d.Ly z x))
    dOld.sp.continuous hz.continuous hlog τ hscalar' (fun w => by
      have he := d.densityData_zeta q z hq hpq hpqper hz hpz w
      change z w=e.zeta w+Real.log (expPartition d.Ly z w.1)
      linarith)
  have hpair := d.finiteWeakResidual_radial_pairing q dOld.p τ B hq hpq hpqper hB hBper dOld.sp.continuous c
  have hrad := d.penalizedFiniteResidual_radial q dOld.p τ κ B hB c
  have hr := TorusLSVData.stepResidual_entropy_bound dOld e hLx hLy τ ρstar hτ hρ hρstar
  have hsum : (∑ i, c i*d.penalizedFiniteResidual q dOld.p τ κ B c i)=0 := by simp only [hzero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  rw [hsum,hpair] at hrad
  change 0=κ*h4Energy d.Lx d.Ly z+rectIntegral e.Lx e.Ly (fun x y => e.stepResidual dOld.p τ (x,y)*z (x,y)) at hrad
  rw [hgauge] at hrad
  have hb : (e.conditionalEntropy-dOld.conditionalEntropy)/τ+(1-ρstar)*e.dissipation/8-
      (2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar) ≤ -κ*h4Energy d.Lx d.Ly z := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hb hτ.le
  have hcancel : τ*((e.conditionalEntropy-dOld.conditionalEntropy)/τ)=e.conditionalEntropy-dOld.conditionalEntropy :=
    mul_div_cancel₀ _ (ne_of_gt hτ)
  change e.conditionalEntropy-dOld.conditionalEntropy+τ*κ*h4Energy d.Lx d.Ly z+
    τ*(1-ρstar)*e.dissipation/8 ≤ τ*(2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar)
  rw [mul_sub,mul_add,hcancel] at hm
  have hf : e.conditionalEntropy-dOld.conditionalEntropy+τ*κ*h4Energy d.Lx d.Ly z+
      τ*((1-ρstar)*e.dissipation/8) ≤ τ*((2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar)) := by
    nlinarith only [hm]
  convert hf using 1 <;> ring

/-- The constructed step has a strictly positive smooth periodic density,
its prescribed marginal and inherited probability mass. The joint density
is a conclusion of the finite zero theorem, not part of its input data. -/
theorem finite_periodic_probability_step (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ κ ρstar : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hqmass : (∫ x in Icc 0 d.Lx, q x)=1)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hind : FiniteBasisIndependentOnRectangle d.Lx d.Ly B) :
    ∃ c : ι → ℝ, ∃ e : TorusLSVData,
      e.Lx=d.Lx ∧ e.Ly=d.Ly ∧ e.p=expDensity d.Ly q (finiteEntropyPotential B c) ∧ e.q=q ∧
      rectIntegral d.Lx d.Ly (fun x y => e.p (x,y))=1 ∧
      d.penalizedFiniteResidual q dOld.p τ κ B c=0 := by
  obtain ⟨c,hc⟩ := d.finite_periodic_step_exists dOld hLx hLy q τ κ ρstar hτ hκ hq hpq hpqper
    hscalar hρ hρstar B hB hBper hind
  let e := d.densityData q (finiteEntropyPotential B c) hq hpq hpqper
    (finiteEntropyPotential_smooth B hB c) (finiteEntropyPotential_periodic d.Lx d.Ly B hBper c)
  refine ⟨c,e,rfl,rfl,rfl,d.densityData_marginal q _ hq hpq hpqper _ _,?_,hc⟩
  change rectIntegral d.Lx d.Ly (fun x y => expDensity d.Ly q (finiteEntropyPotential B c) (x,y))=1
  rw [expDensity_mass d.Lx d.Ly d.hLy q _ (finiteEntropyPotential_smooth B hB c).continuous]
  exact hqmass
end PeriodicLSVCoefficients
end
end LSV
