import LSV.FiniteFourierWeakStep

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Independent scalar-grid inputs for the FIXED smooth-torus construction.
There is no joint solution at positive time, no finite zero, no entropy
estimate and no compactness conclusion among these fields. -/
structure PeriodicScalarGrid (N : ℕ) where
  initial : TorusLSVData
  coeff : Fin N → PeriodicLSVCoefficients
  coeffLx : ∀ i, (coeff i).Lx=initial.Lx
  coeffLy : ∀ i, (coeff i).Ly=initial.Ly
  q : Fin (N+1) → ℝ → ℝ
  smooth_q : ∀ k, ContDiff ℝ ∞ (q k)
  positive_q : ∀ k x, 0 < q k x
  periodic_q : ∀ k, Function.Periodic (q k) initial.Lx
  mass_q : ∀ k, (∫ x in Icc 0 initial.Lx, q k x)=1
  initial_q : q 0=initial.q
  tau : ℝ
  positive_tau : 0 < tau
  scalar_step : ∀ i x, (q i.succ x-q i.castSucc x)/tau=scalarForward (coeff i).a (q i.succ) x
  rhoStar : ℝ
  rhoStar_lt_one : rhoStar < 1
  correlation : ∀ i w, |(coeff i).rho w| ≤ rhoStar

namespace PeriodicScalarGrid
variable {N : ℕ}

def generators (g : PeriodicScalarGrid N) (m : ℕ) :=
  realFourierGenerators g.initial.Lx g.initial.Ly m
abbrev Coefficients (g : PeriodicScalarGrid N) (m : ℕ) :=
  Fin (Module.finrank ℝ (finiteEntropySpan (g.generators m))) → ℝ
def basisFunctions (g : PeriodicScalarGrid N) (m : ℕ) :=
  finiteEntropySpanBasisFunctions (g.generators m)

theorem basis_profile (g : PeriodicScalarGrid N) (m : ℕ) (j) :
    g.basisFunctions m j ∈ periodicEntropySubmodule g.initial.Lx g.initial.Ly :=
  finiteEntropySpanBasis_profile _ _ _
    (realFourierGenerators_profile _ _ g.initial.hLx g.initial.hLy m) j

theorem basis_periodic_coeff (g : PeriodicScalarGrid N) (m : ℕ) (i : Fin N) (j) :
    PeriodicXY (g.basisFunctions m j) (g.coeff i).Lx (g.coeff i).Ly := by
  rw [g.coeffLx,g.coeffLy]
  exact (g.basis_profile m j).2.1

def candidate (g : PeriodicScalarGrid N) (m : ℕ) (i : Fin N) (c : g.Coefficients m) : TorusLSVData :=
  (g.coeff i).densityData (g.q i.succ) (finiteEntropyPotential (g.basisFunctions m) c)
    (g.smooth_q _) (g.positive_q _) (by rw [g.coeffLx]; exact g.periodic_q _)
    (finiteEntropyPotential_smooth _ (fun j => (g.basis_profile m j).1) c)
    (finiteEntropyPotential_periodic _ _ _ (g.basis_periodic_coeff m i) c)

theorem candidate_marginal (g : PeriodicScalarGrid N) (m : ℕ) (i : Fin N) (c : g.Coefficients m) :
    (g.candidate m i c).q=g.q i.succ :=
  (g.coeff i).densityData_marginal _ _ _ _ _ _ _

def State (g : PeriodicScalarGrid N) (k : Fin (N+1)) :=
  {e : TorusLSVData // e.Lx=g.initial.Lx ∧ e.Ly=g.initial.Ly ∧ e.q=g.q k}

def Step (g : PeriodicScalarGrid N) (m : ℕ) (κ : ℝ) (i : Fin N) (old new : TorusLSVData) : Prop :=
  ∃ c : g.Coefficients m, new=g.candidate m i c ∧
    (g.coeff i).penalizedFiniteResidual (g.q i.succ) old.p g.tau κ (g.basisFunctions m) c=0 ∧
    new.conditionalEntropy-old.conditionalEntropy+g.tau*κ*h4Energy g.initial.Lx g.initial.Ly
      (finiteEntropyPotential (g.basisFunctions m) c)+g.tau*(1-g.rhoStar)*new.dissipation/8 ≤
      g.tau*(2*new.sourceH+new.sourceJ/2+new.sourceHx/2)/(1-g.rhoStar)

/-- A successor is CONSTRUCTED from any previous state with the right
marginal. No positive-time joint state is assumed by the grid data. -/
theorem successor_exists (g : PeriodicScalarGrid N) (m : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (i : Fin N) (old : g.State i.castSucc) :
    ∃ new : g.State i.succ, g.Step m κ i old.1 new.1 := by
  have hLx : old.1.Lx=(g.coeff i).Lx := old.2.1.trans (g.coeffLx i).symm
  have hLy : old.1.Ly=(g.coeff i).Ly := old.2.2.1.trans (g.coeffLy i).symm
  have hqper : Function.Periodic (g.q i.succ) (g.coeff i).Lx := by
    rw [g.coeffLx]
    exact g.periodic_q _
  have hscalar : ∀ x, (g.q i.succ x-old.1.q x)/g.tau=scalarForward (g.coeff i).a (g.q i.succ) x := by
    rw [old.2.2.2]
    exact g.scalar_step i
  have hind : FiniteBasisIndependentOnRectangle (g.coeff i).Lx (g.coeff i).Ly (g.basisFunctions m) := by
    rw [g.coeffLx,g.coeffLy]
    exact finiteEntropySpanBasis_independent _ _ g.initial.hLx g.initial.hLy _
      (realFourierGenerators_profile _ _ g.initial.hLx g.initial.hLy m)
  obtain ⟨c,hc⟩ := (g.coeff i).finite_periodic_step_exists old.1 hLx hLy (g.q i.succ) g.tau κ
    g.rhoStar g.positive_tau hκ (g.smooth_q _) (g.positive_q _) hqper hscalar
    (g.correlation i) g.rhoStar_lt_one (g.basisFunctions m) (fun j => (g.basis_profile m j).1)
    (g.basis_periodic_coeff m i) hind
  let new : g.State i.succ := ⟨g.candidate m i c,g.coeffLx i,g.coeffLy i,g.candidate_marginal m i c⟩
  have hE := (g.coeff i).finite_periodic_step_entropy old.1 hLx hLy (g.q i.succ) g.tau κ
    g.rhoStar g.positive_tau (g.smooth_q _) (g.positive_q _) hqper hscalar
    (g.correlation i) g.rhoStar_lt_one (g.basisFunctions m) (fun j => (g.basis_profile m j).1)
    (g.basis_periodic_coeff m i) c hc
  refine ⟨new,c,rfl,hc,?_⟩
  change new.1.conditionalEntropy-old.1.conditionalEntropy+g.tau*κ*h4Energy (g.coeff i).Lx (g.coeff i).Ly
    (finiteEntropyPotential (g.basisFunctions m) c)+g.tau*(1-g.rhoStar)*new.1.dissipation/8 ≤
    g.tau*(2*new.1.sourceH+new.1.sourceJ/2+new.1.sourceHx/2)/(1-g.rhoStar) at hE
  rw [g.coeffLx i,g.coeffLy i] at hE
  exact hE

theorem state_mass (g : PeriodicScalarGrid N) (k : Fin (N+1)) (s : g.State k) :
    rectIntegral g.initial.Lx g.initial.Ly (fun x y => s.1.p (x,y))=1 := by
  have hm : (fun x => ∫ y in Icc 0 g.initial.Ly, s.1.p (x,y))=g.q k := by
    have hy := congrArg (fun L : ℝ => marginal L s.1.p) s.2.2.1
    exact hy.symm.trans s.2.2.2
  unfold rectIntegral
  rw [hm]
  exact g.mass_q k

/-- A full finite sequence of positive smooth periodic steps exists, with
its initial density and exact probability marginals at EVERY grid time.
Dependent induction uses the proved finite-step zero theorem at each step. -/
theorem finite_periodic_grid_exists (g : PeriodicScalarGrid N) (m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ D : Fin (N+1) → TorusLSVData,
      D 0=g.initial ∧
      (∀ k, (D k).Lx=g.initial.Lx ∧ (D k).Ly=g.initial.Ly ∧ (D k).q=g.q k) ∧
      (∀ k, rectIntegral g.initial.Lx g.initial.Ly (fun x y => (D k).p (x,y))=1) ∧
      ∀ i : Fin N, g.Step m κ i (D i.castSucc) (D i.succ) := by
  let init : g.State 0 := ⟨g.initial,rfl,rfl,g.initial_q.symm⟩
  choose next hnext using (g.successor_exists m κ hκ)
  let states : (k : Fin (N+1)) → g.State k := Fin.induction init (fun i s => next i s)
  refine ⟨fun k => (states k).1,?_,fun k => (states k).2,fun k => g.state_mass k (states k),?_⟩
  · rfl
  · intro i
    have hi := hnext i (states i.castSucc)
    simpa only [states,Fin.induction_succ] using hi
end PeriodicScalarGrid
end
end LSV
