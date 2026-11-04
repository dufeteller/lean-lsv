import LSV.FiniteH4Penalty

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace TorusLSVData

theorem dissipation_nonnegative (d : TorusLSVData) : 0 ≤ d.dissipation := by
  apply integral_nonneg
  intro x
  apply integral_nonneg
  intro y
  exact mul_nonneg (d.pp (x,y)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
end TorusLSVData

namespace PeriodicLSVCoefficients
variable {ι : Type*} [Fintype ι]

def penalizedFiniteResidual (d : PeriodicLSVCoefficients) (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ)
    (τ κ : ℝ) (B : ι → ℝ × ℝ → ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  finiteH4Penalty d.Lx d.Ly κ B c i+d.finiteWeakResidual q pOld τ B c i

theorem penalizedFiniteResidual_continuous (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ κ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hq : Continuous q) (hpOld : Continuous pOld) (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    Continuous (d.penalizedFiniteResidual q pOld τ κ B) :=
  (finiteH4Penalty_continuous d.Lx d.Ly κ B).add
    (d.finiteWeakResidual_continuous q pOld τ B hq hpOld hB)

theorem penalizedFiniteResidual_radial (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ κ : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    (∑ i, c i*d.penalizedFiniteResidual q pOld τ κ B c i) =
      κ*h4Energy d.Lx d.Ly (finiteEntropyPotential B c)+∑ i, c i*d.finiteWeakResidual q pOld τ B c i := by
  simp only [penalizedFiniteResidual,mul_add,Finset.sum_add_distrib]
  rw [finiteH4Penalty_radial d.Lx d.Ly κ B hB c]

/-- Uniform radial coercivity for the ACTUAL H4-penalised finite system.
The constant is constructed from the uniform source theorem; no bound on
sources, residual or candidate densities is supplied by the caller. -/
theorem penalizedFiniteResidual_uniform_lower (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ ρstar : ℝ) (hτ : 0 < τ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ι → ℝ × ℝ → ℝ)
      (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
      (κ : ℝ) (c : ι → ℝ),
      κ*h4Energy d.Lx d.Ly (finiteEntropyPotential B c)-C ≤
        ∑ i, c i*d.penalizedFiniteResidual q dOld.p τ κ B c i := by
  obtain ⟨G,hG,hsource⟩ := d.exponential_sources_uniform q hq hpq hpqper ρstar hρstar
  let A := (dOld.conditionalEntropy+(∫ x in Icc 0 d.Lx, q x)*Real.log d.Ly)/τ
  refine ⟨|A+G|,abs_nonneg _,?_⟩
  intro B hB hBper κ c
  let z := finiteEntropyPotential B c
  let hz := finiteEntropyPotential_smooth B hB c
  let hpz := finiteEntropyPotential_periodic d.Lx d.Ly B hBper c
  let e := d.densityData q z hq hpq hpqper hz hpz
  have hr := d.finiteWeakResidual_entropy_lower dOld hLx hLy q τ ρstar hτ B
    hq hpq hpqper hB hBper hscalar hρ hρstar c
  have hs := hsource z hz hpz
  have hD : 0 ≤ (1-ρstar)*e.dissipation/8 := by
    exact div_nonneg (mul_nonneg (by linarith) e.dissipation_nonnegative) (by norm_num)
  have hA : -(dOld.conditionalEntropy+(∫ x in Icc 0 d.Lx, q x)*Real.log d.Ly)/τ = -A := by
    dsimp [A]
    ring
  rw [hA] at hr
  have hc' : -|A+G| ≤ -(A+G) := neg_le_neg (le_abs_self (A+G))
  rw [d.penalizedFiniteResidual_radial q dOld.p τ κ B hB c]
  change -A+(1-ρstar)*e.dissipation/8-
    (2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar) ≤ _ at hr
  linarith

/-- On any level where kappa times the true H4 energy exceeds C, the
radial pairing points outward. Positive definiteness/coercivity of the
chosen Fourier basis and existence of a zero still require separate proofs. -/
theorem penalizedFiniteResidual_outward_of_energy (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (pOld : ℝ × ℝ → ℝ) (τ κ C : ℝ)
    (B : ι → ℝ × ℝ → ℝ) (c : ι → ℝ)
    (hlower : κ*h4Energy d.Lx d.Ly (finiteEntropyPotential B c)-C ≤
      ∑ i, c i*d.penalizedFiniteResidual q pOld τ κ B c i)
    (hlarge : C < κ*h4Energy d.Lx d.Ly (finiteEntropyPotential B c)) :
    0 < ∑ i, c i*d.penalizedFiniteResidual q pOld τ κ B c i := by linarith
end PeriodicLSVCoefficients
end
end LSV
