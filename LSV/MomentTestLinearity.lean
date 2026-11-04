import LSV.AllFourierMomentControl

open MeasureTheory Set
open scoped BigOperators ContDiff
namespace LSV
noncomputable section

theorem densityTestPairing_add (Lx Ly : ℝ) (p φ ψ : ℝ × ℝ → ℝ)
    (hp : Continuous p) (hφ : Continuous φ) (hψ : Continuous ψ) :
    densityTestPairing Lx Ly p (fun z => φ z+ψ z)=
      densityTestPairing Lx Ly p φ+densityTestPairing Lx Ly p ψ := by
  unfold densityTestPairing
  simp_rw [mul_add]
  exact rectIntegral_add Lx Ly _ _ (hp.mul hφ) (hp.mul hψ)

theorem densityTestPairing_const_mul (Lx Ly c : ℝ) (p φ : ℝ × ℝ → ℝ) :
    densityTestPairing Lx Ly p (fun z => c*φ z)=c*densityTestPairing Lx Ly p φ := by
  unfold densityTestPairing
  simp_rw [mul_left_comm (p _) c]
  exact rectIntegral_const_mul Lx Ly c _

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem momentInterpolant_add (s : g.FiniteFourierTrajectory m κ) (φ ψ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hψ : Continuous ψ) (t : ℝ) :
    s.momentInterpolant (fun z => φ z+ψ z) t=s.momentInterpolant φ t+s.momentInterpolant ψ t := by
  have he (k : Fin (N+1)) := densityTestPairing_add g.initial.Lx g.initial.Ly (s.D k).p
    φ ψ (s.D k).sp.continuous hφ hψ
  unfold momentInterpolant finiteJumpPath
  simp_rw [he]
  have hf (i : Fin N) :
      (densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ+
       densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p ψ-
       (densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ+
       densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p ψ))*
       rightHeaviside ((i.val:ℝ)*g.tau) t=
      (densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
       densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ)*rightHeaviside ((i.val:ℝ)*g.tau) t+
      (densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p ψ-
       densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p ψ)*rightHeaviside ((i.val:ℝ)*g.tau) t := by ring
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  ring

theorem momentInterpolant_const_mul (s : g.FiniteFourierTrajectory m κ)
    (c : ℝ) (φ : ℝ × ℝ → ℝ) (t : ℝ) :
    s.momentInterpolant (fun z => c*φ z) t=c*s.momentInterpolant φ t := by
  unfold momentInterpolant finiteJumpPath
  simp_rw [densityTestPairing_const_mul]
  simp_rw [← mul_sub, mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Time interpolation preserves the genuine finite linear combinations of
continuous tests, not just their endpoint pairings. -/
theorem momentInterpolant_finset_sum {ι : Type*} (s : g.FiniteFourierTrajectory m κ)
    (I : Finset ι) (φ : ι → ℝ × ℝ → ℝ) (hφ : ∀ i, Continuous (φ i)) (t : ℝ) :
    s.momentInterpolant (fun z => ∑ i ∈ I, φ i z) t=
      ∑ i ∈ I, s.momentInterpolant (φ i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [momentInterpolant,finiteJumpPath,densityTestPairing,rectIntegral]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [s.momentInterpolant_add (φ i) (fun z => ∑ j ∈ I, φ j z) (hφ i)
      (continuous_finsetSum I (fun j _ => hφ j)) t,ih]
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
