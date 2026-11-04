import LSV.H4PairingBounds

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

def densityTestPairing (Lx Ly : ℝ) (p φ : ℝ × ℝ → ℝ) : ℝ :=
  rectIntegral Lx Ly (fun x y => p (x,y)*φ (x,y))

namespace TorusLSVData

/-- Expand a genuine step residual against an arbitrary continuous test.
No equation or flux formula is an input to this algebra of actual integrals. -/
theorem stepResidual_moment_pairing (d : TorusLSVData) (pOld φ : ℝ × ℝ → ℝ) (τ : ℝ)
    (hpOld : Continuous pOld) (hφ : Continuous φ) :
    rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*φ (x,y))=
      (densityTestPairing d.Lx d.Ly d.p φ-densityTestPairing d.Lx d.Ly pOld φ)/τ-
      rectIntegral d.Lx d.Ly (fun x y => φ (x,y)*d.operator (x,y)) := by
  let I := rectFunctional d.Lx d.Ly
  let u : C(ℝ × ℝ,ℝ) := ⟨fun w => d.p w*φ w,d.sp.continuous.mul hφ⟩
  let v : C(ℝ × ℝ,ℝ) := ⟨fun w => pOld w*φ w,hpOld.mul hφ⟩
  let f : C(ℝ × ℝ,ℝ) := ⟨fun w => φ w*d.operator w,hφ.mul d.smooth_operator.continuous⟩
  have he : rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*φ (x,y))=
      I ((τ⁻¹ : ℝ) • (u-v)-f) := by
    congr 1
    funext x y
    change (((d.p (x,y)-pOld (x,y))/τ)-d.operator (x,y))*φ (x,y)=
      τ⁻¹*(d.p (x,y)*φ (x,y)-pOld (x,y)*φ (x,y))-φ (x,y)*d.operator (x,y)
    ring
  rw [he,map_sub,map_smul,map_sub]
  change τ⁻¹*(densityTestPairing d.Lx d.Ly d.p φ-densityTestPairing d.Lx d.Ly pOld φ)-
    rectIntegral d.Lx d.Ly (fun x y => φ (x,y)*d.operator (x,y))=_
  ring
end TorusLSVData

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- Every stored solved trajectory satisfies the actual integrated weak
equation against all functions in the true finite Fourier span. -/
theorem step_weak_on_span (s : g.FiniteFourierTrajectory m κ) (i : Fin N)
    (φ : ℝ × ℝ → ℝ) (hφ : φ ∈ finiteEntropySpan (g.generators m)) :
    κ*h4Pairing g.initial.Lx g.initial.Ly φ
      (finiteEntropyPotential (g.basisFunctions m) (s.c i))+
    rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => (s.D i.succ).stepResidual (s.D i.castSucc).p g.tau (x,y)*φ (x,y))=0 := by
  have hB : ∀ j, (g.generators m j) ∈ periodicEntropySubmodule (g.coeff i).Lx (g.coeff i).Ly := by
    rw [g.coeffLx i,g.coeffLy i]
    exact realFourierGenerators_profile _ _ g.initial.hLx g.initial.hLy m
  have hqper : Function.Periodic (g.q i.succ) (g.coeff i).Lx := by
    rw [g.coeffLx i]
    exact g.periodic_q _
  have hh := (g.coeff i).finite_periodic_step_weak_on_span (g.q i.succ) (s.D i.castSucc).p g.tau κ
    (g.smooth_q _) (g.positive_q _) hqper (s.D i.castSucc).sp.continuous
    (g.generators m) hB (s.c i) (s.residual_eq i) φ hφ
  change κ*h4Pairing (g.coeff i).Lx (g.coeff i).Ly φ
    (finiteEntropyPotential (g.basisFunctions m) (s.c i))+
    rectIntegral (g.coeff i).Lx (g.coeff i).Ly
      (fun x y => (g.candidate m i (s.c i)).stepResidual (s.D i.castSucc).p g.tau (x,y)*φ (x,y))=0 at hh
  rw [← s.candidate_eq i,g.coeffLx i,g.coeffLy i] at hh
  exact hh

/-- Exact increment identity for density moments, derived from the actual
finite residual equations and H4 derivative pairing. Scalar tests outside
the zero-factor-mean span still require the independent marginal equation. -/
theorem moment_increment_on_span (s : g.FiniteFourierTrajectory m κ) (i : Fin N)
    (φ : ℝ × ℝ → ℝ) (hφ : φ ∈ finiteEntropySpan (g.generators m)) :
    densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
      densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ=
    g.tau*rectIntegral g.initial.Lx g.initial.Ly (fun x y => φ (x,y)*(s.D i.succ).operator (x,y))-
      g.tau*κ*h4Pairing g.initial.Lx g.initial.Ly φ
        (finiteEntropyPotential (g.basisFunctions m) (s.c i)) := by
  have hprof := finiteEntropySpan_le_profile _ _ _ (realFourierGenerators_profile _ _ g.initial.hLx g.initial.hLy m) hφ
  have hh := s.step_weak_on_span i φ hφ
  have hexp := (s.D i.succ).stepResidual_moment_pairing (s.D i.castSucc).p φ g.tau
    (s.D i.castSucc).sp.continuous hprof.1.continuous
  rw [(s.profile i.succ).1,(s.profile i.succ).2.1] at hexp
  rw [hexp] at hh
  have hn : g.tau ≠ 0 := ne_of_gt g.positive_tau
  have he := congrArg (fun r : ℝ => g.tau*r) hh
  field_simp [hn] at he
  nlinarith
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
