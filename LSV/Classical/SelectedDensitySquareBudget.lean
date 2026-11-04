import LSV.SelectedDensitySquareBudget
import LSV.Classical.OriginalPeriodicExistence

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The actual selected densities have a uniform L2 bound, DERIVED from
S.fisher_budget and probability mass. No density moment is assumed. -/
theorem density_square_uniform_budget :
    ∃ C : ℝ, 0≤C ∧ ∀ n,
      Integrable (fun w => (S.density n w)^2)
        (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      (∫ w, (S.density n w)^2 ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))≤C := by
  let C := g.T*(2*(1/g.initial.Lx+1/g.initial.Ly)^2)+4*S.B
  have hC : 0≤C := by
    dsimp [C]
    exact add_nonneg (mul_nonneg g.positive_T.le (by positivity)) (mul_nonneg (by norm_num) S.nonnegative_B)
  refine ⟨C,hC,?_⟩
  intro n
  let s := S.trajectory n
  refine ⟨s.gridDensity_square_integrable,?_⟩
  change (∫ w : ℝ × (ℝ × ℝ), (s.gridDensity w.1 w.2)^2
    ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))≤C
  have hi := s.gridDensity_square_integral
  change (∫ w : ℝ × (ℝ × ℝ), (s.gridDensity w.1 w.2)^2
    ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=_ at hi
  rw [hi]
  have hm (i : Fin (n+1)) : rectIntegral (s.D i.succ).Lx (s.D i.succ).Ly
      (fun x y => (s.D i.succ).p (x,y))=1 := by
    rw [(s.profile _).1,(s.profile _).2.1]
    exact s.mass _
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left ((s.D i.succ).density_square_fisher (hm i))
      (g.tau_positive (n+1) (Nat.succ_pos n)).le)
  simp_rw [(s.profile _).1,(s.profile _).2.1] at hb
  have he : (∑ i : Fin (n+1), g.tau (n+1)*
      (2*(1/g.initial.Lx+1/g.initial.Ly)^2+4*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)))=
      g.T*(2*(1/g.initial.Lx+1/g.initial.Ly)^2)+
      4*(∑ i : Fin (n+1), g.tau (n+1)*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,g.total_grid_time (n+1) (Nat.succ_pos n),Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  change (∑ i : Fin (n+1), g.tau (n+1)*rectIntegral g.initial.Lx g.initial.Ly
    (fun x y => ((s.D i.succ).p (x,y))^2))≤
    (∑ i : Fin (n+1), g.tau (n+1)*
      (2*(1/g.initial.Lx+1/g.initial.Ly)^2+4*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher))) at hb
  rw [he] at hb
  have hf := S.fisher_budget n
  exact hb.trans (by dsimp [C]; linarith)
end ClassicalSelectedFiniteDensitySequence

end
end LSV
