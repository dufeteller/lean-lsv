import LSV.FiniteH4WeakEquation

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace PeriodicLSVCoefficients
variable {ι : Type*} [Fintype ι]

/-- The solved coordinate equations imply the real integrated weak equation
for ALL functions in the generated finite space. The representation and
regularity of the tests are derived from the chosen span. -/
theorem finite_periodic_step_weak_on_span (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ κ : ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hpOld : Continuous pOld) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, B i ∈ periodicEntropySubmodule d.Lx d.Ly)
    (c : Fin (Module.finrank ℝ (finiteEntropySpan B)) → ℝ)
    (hzero : d.penalizedFiniteResidual q pOld τ κ (finiteEntropySpanBasisFunctions B) c=0)
    (φ : ℝ × ℝ → ℝ) (hφ : φ ∈ finiteEntropySpan B) :
    let BB := finiteEntropySpanBasisFunctions B;
    let e := d.densityData q (finiteEntropyPotential BB c) hq hpq hpqper
      (finiteEntropyPotential_smooth BB (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B hB i).1) c)
      (finiteEntropyPotential_periodic d.Lx d.Ly BB (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B hB i).2.1) c);
    κ*h4Pairing d.Lx d.Ly φ (finiteEntropyPotential BB c)+
      rectIntegral d.Lx d.Ly (fun x y => e.stepResidual pOld τ (x,y)*φ (x,y))=0 := by
  obtain ⟨b,hb⟩ := finiteEntropySpanBasis_representation B φ hφ
  have he := d.finite_periodic_step_weak_equation q pOld τ κ (finiteEntropySpanBasisFunctions B)
    hq hpq hpqper (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B hB i).1)
    (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B hB i).2.1) hpOld c hzero b
  simpa only [hb] using he

/-- Existence of a genuine finite Fourier weak step, with no assumed zero,
Fourier independence, source estimate or weak flux identity. The scalar
implicit step remains independent, as required by the construction. -/
theorem finite_fourier_weak_step_exists (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ κ ρstar : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1) (m : ℕ) :
    let B := realFourierGenerators d.Lx d.Ly m;
    let BB := finiteEntropySpanBasisFunctions B;
    ∃ c : Fin (Module.finrank ℝ (finiteEntropySpan B)) → ℝ,
      d.penalizedFiniteResidual q dOld.p τ κ BB c=0 ∧
      let e := d.densityData q (finiteEntropyPotential BB c) hq hpq hpqper
        (finiteEntropyPotential_smooth BB (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B
          (realFourierGenerators_profile d.Lx d.Ly d.hLx d.hLy m) i).1) c)
        (finiteEntropyPotential_periodic d.Lx d.Ly BB (fun i => (finiteEntropySpanBasis_profile d.Lx d.Ly B
          (realFourierGenerators_profile d.Lx d.Ly d.hLx d.hLy m) i).2.1) c);
      ∀ φ ∈ finiteEntropySpan B, κ*h4Pairing d.Lx d.Ly φ (finiteEntropyPotential BB c)+
        rectIntegral d.Lx d.Ly (fun x y => e.stepResidual dOld.p τ (x,y)*φ (x,y))=0 := by
  obtain ⟨c,hc⟩ := d.finite_fourier_periodic_step_exists dOld hLx hLy q τ κ ρstar hτ hκ hq hpq hpqper
    hscalar hρ hρstar m
  refine ⟨c,hc,?_⟩
  dsimp only
  intro φ hφ
  exact d.finite_periodic_step_weak_on_span q dOld.p τ κ hq hpq hpqper dOld.sp.continuous
    (realFourierGenerators d.Lx d.Ly m) (realFourierGenerators_profile d.Lx d.Ly d.hLx d.hLy m) c hc φ hφ
end PeriodicLSVCoefficients
end
end LSV
