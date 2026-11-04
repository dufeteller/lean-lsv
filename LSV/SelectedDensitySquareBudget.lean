import LSV.ActualDensitySquareBound

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem gridDensity_square_integrable (s : g.FiniteFourierTrajectory m κ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => (s.gridDensity w.1 w.2)^2)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  apply (integrable_prod_iff (s.gridDensity_measurable.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun t => continuous_rect_integrable g.initial.Lx g.initial.Ly (fun x y => (s.gridDensity t (x,y))^2) ((s.gridDensity_smooth_slice t).continuous.pow 2))
  · have hi := s.gridDensity_functional_integrable
      (fun p => rectIntegral g.initial.Lx g.initial.Ly (fun x y => (p (x,y))^2)) (by simp [rectIntegral])
    apply hi.congr
    apply ae_of_all
    intro t
    simp_rw [Real.norm_eq_abs,abs_pow,sq_abs]
    exact rectIntegral_eq_product_integral _ _ _ ((s.gridDensity_smooth_slice t).continuous.pow 2)

theorem gridDensity_square_integral (s : g.FiniteFourierTrajectory m κ) :
    (∫ w : ℝ × (ℝ × ℝ), (s.gridDensity w.1 w.2)^2
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=
      ∑ i : Fin N, g.tau*rectIntegral g.initial.Lx g.initial.Ly (fun x y => ((s.D i.succ).p (x,y))^2) := by
  rw [integral_prod _ s.gridDensity_square_integrable]
  have he (t : ℝ) : (∫ z, (s.gridDensity t z)^2 ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
      rectIntegral g.initial.Lx g.initial.Ly (fun x y => (s.gridDensity t (x,y))^2) :=
    (rectIntegral_eq_product_integral _ _ _ ((s.gridDensity_smooth_slice t).continuous.pow 2)).symm
  simp_rw [he]
  exact s.gridDensity_functional_integral
    (fun p => rectIntegral g.initial.Lx g.initial.Ly (fun x y => (p (x,y))^2)) (by simp [rectIntegral])

end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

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
end SelectedFiniteDensitySequence
end
end LSV
