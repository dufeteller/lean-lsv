import LSV.EntropyQuadratureMass

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The ACTUAL discrete entropy estimate becomes the tested distributional
inequality with an explicit time-quadrature residual controlled by L1 masses.
In particular no pointwise dissipation bound is introduced. -/
theorem actual_entropy_distribution_residual (s : g.FiniteFourierTrajectory m κ)
    (hκ : 0≤κ) (φ : scalarCompactTests)
    (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 ((N:ℝ)*g.tau))
    (hp : ∀ t, 0≤φ t) (K : NNReal) (hLip : LipschitzWith K (φ : ℝ → ℝ)) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*s.gridEntropy t)+
      ((1-g.rhoStar)/8)*(∫ t, φ t*s.gridDissipation t) ≤
      (∫ t, φ t*s.gridEntropySource t)+(K:ℝ)*g.tau*
        ((∑ i : Fin N, g.tau*|((2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+
          (s.D i.succ).sourceHx/2)/(1-g.rhoStar))|)+
        ((1-g.rhoStar)/8)*(∑ i : Fin N, g.tau*|(s.D i.succ).dissipation|)) := by
  let c := (1-g.rhoStar)/8
  let A := fun i : Fin N => (s.D i.succ).dissipation
  let G := fun i : Fin N =>
    (2*(s.D i.succ).sourceH+(s.D i.succ).sourceJ/2+(s.D i.succ).sourceHx/2)/(1-g.rhoStar)
  have hc : 0≤c := by dsimp [c]; linarith [g.rhoStar_lt_one]
  have hd := finiteCellStep_left_quadrature_mass_bound g.tau g.positive_tau.le A φ K hLip
  have hg := finiteCellStep_left_quadrature_mass_bound g.tau g.positive_tau.le G φ K hLip
  have hh := s.actual_grid_entropy_compact_test hκ φ hs hp
  have hsumD : (∑ i : Fin N, φ ((i.val:ℝ)*g.tau)*
      (g.tau*c*A i))=c*(∑ i : Fin N, g.tau*φ ((i.val:ℝ)*g.tau)*A i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hsumG : (∑ i : Fin N, φ ((i.val:ℝ)*g.tau)*g.tau*G i)=
      ∑ i : Fin N, g.tau*φ ((i.val:ℝ)*g.tau)*G i := by
    apply Finset.sum_congr rfl; intro i _; ring
  change -(∫ t, deriv (φ : ℝ → ℝ) t*s.gridEntropy t)+
    (∑ i : Fin N, φ ((i.val:ℝ)*g.tau)*(g.tau*c*A i)) ≤
    ∑ i : Fin N, φ ((i.val:ℝ)*g.tau)*g.tau*G i at hh
  rw [hsumD,hsumG] at hh
  have hdu := (abs_le.mp hd).2
  have hgl := (abs_le.mp hg).1
  have hm := mul_le_mul_of_nonneg_left hdu hc
  change -(∫ t, deriv (φ : ℝ → ℝ) t*s.gridEntropy t)+
    c*(∫ t, φ t*finiteCellStep g.tau A t) ≤
    (∫ t, φ t*finiteCellStep g.tau G t)+(K:ℝ)*g.tau*
      ((∑ i : Fin N, g.tau*|G i|)+c*(∑ i : Fin N, g.tau*|A i|))
  nlinarith
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
