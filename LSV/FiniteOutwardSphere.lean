import LSV.FiniteH4Coercivity

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace PeriodicLSVCoefficients
variable {ι : Type*} [Fintype ι]

/-- All analytic hypotheses for the finite topological zero argument are
DERIVED for the actual LSV residual. The discretization family must still
be instantiated as an independent Fourier family; existence of a zero is
not a premise or a conclusion of this outward-sphere theorem. -/
theorem penalizedFiniteResidual_outward_sphere (d : PeriodicLSVCoefficients)
    (dOld : TorusLSVData) (hLx : dOld.Lx=d.Lx) (hLy : dOld.Ly=d.Ly)
    (q : ℝ → ℝ) (τ κ ρstar : ℝ) (hτ : 0 < τ) (hκ : 0 < κ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hscalar : ∀ x, (q x-dOld.q x)/τ=scalarForward d.a q x)
    (hρ : ∀ w, |d.rho w| ≤ ρstar) (hρstar : ρstar < 1)
    (B : ι → ℝ × ℝ → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBper : ∀ i, PeriodicXY (B i) d.Lx d.Ly)
    (hind : FiniteBasisIndependentOnRectangle d.Lx d.Ly B) :
    Continuous (d.penalizedFiniteResidual q dOld.p τ κ B) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ c : ι → ℝ, ‖c‖=R →
        0 < ∑ i, c i*d.penalizedFiniteResidual q dOld.p τ κ B c i := by
  refine ⟨d.penalizedFiniteResidual_continuous q dOld.p τ κ B hq.continuous dOld.sp.continuous hB,?_⟩
  obtain ⟨C,hC,hbound⟩ := d.penalizedFiniteResidual_uniform_lower (ι := ι) dOld hLx hLy q τ ρstar hτ
    hq hpq hpqper hscalar hρ hρstar
  obtain ⟨lam,hlam,hcoerce⟩ := h4Energy_coercive_of_independent d.Lx d.Ly d.hLx d.hLy B hB hind
  let R := Real.sqrt ((C+1)/(κ*lam))
  have hprod : 0 < κ*lam := mul_pos hκ hlam
  have hratio : 0 < (C+1)/(κ*lam) := div_pos (by linarith) hprod
  have hR : 0 < R := Real.sqrt_pos.mpr hratio
  refine ⟨R,hR,?_⟩
  intro c hc
  have hsq : R^2=(C+1)/(κ*lam) := Real.sq_sqrt hratio.le
  have he := (eq_div_iff (ne_of_gt hprod)).mp hsq
  have hlarge : C < κ*(lam*R^2) := by nlinarith
  have hEc := hcoerce c
  rw [hc] at hEc
  have hmul := mul_le_mul_of_nonneg_left hEc hκ.le
  have hlast : C < κ*h4Energy d.Lx d.Ly (finiteEntropyPotential B c) := hlarge.trans_le hmul
  exact d.penalizedFiniteResidual_outward_of_energy q dOld.p τ κ C B c
    (hbound B hB hBper κ c) hlast
end PeriodicLSVCoefficients
end
end LSV
