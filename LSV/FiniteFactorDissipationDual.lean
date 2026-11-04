import LSV.ActualDensitySpatialWeakDerivatives

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace TorusLSVData

/-- The factor part of the ACTUAL centered dissipation bounds every genuine
periodic factor dual test, by integration by parts and a completed square. -/
theorem factor_dissipation_dual_bound (d : TorusLSVData)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpψ : PeriodicXY ψ d.Lx d.Ly) :
    -2*(∫ z, d.p z*partialY ψ z ∂rectangleMeasure d.Lx d.Ly)-
      (∫ z, (d.p z/(d.eta z.2)^2)*(ψ z)^2 ∂rectangleMeasure d.Lx d.Ly) ≤ d.dissipation := by
  have hD := (smooth_partialY _ d.sp).continuous
  have hη : Continuous (fun z : ℝ × ℝ => d.eta z.2) := d.seta.continuous.comp continuous_snd
  have hc : Continuous (fun z => d.p z/(d.eta z.2)^2) :=
    d.sp.continuous.div (hη.pow 2) (fun z => pow_ne_zero _ (ne_of_gt (d.peta z.2)))
  have hIBP := smooth_rect_ibp_y d.Lx d.Ly d.hLy d.p ψ d.sp hψ d.per_p hpψ
  rw [rectIntegral_eq_product_integral _ _ (fun z => d.p z*partialY ψ z)
    (d.sp.continuous.mul (smooth_partialY _ hψ).continuous),
    rectIntegral_eq_product_integral _ _ (fun z => partialY d.p z*ψ z) (hD.mul hψ.continuous)] at hIBP
  change (∫ z, d.p z*partialY ψ z ∂rectangleMeasure d.Lx d.Ly)=
    -(∫ z, partialY d.p z*ψ z ∂rectangleMeasure d.Lx d.Ly) at hIBP
  have h1 : Integrable (fun z => 2*(partialY d.p z*ψ z)) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => 2*(partialY d.p (x,y)*ψ (x,y)))
      (continuous_const.mul (hD.mul hψ.continuous))
  have h2 : Integrable (fun z => (d.p z/(d.eta z.2)^2)*(ψ z)^2) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable _ _ (fun x y => (d.p (x,y)/(d.eta y)^2)*(ψ (x,y))^2)
      (hc.mul (hψ.continuous.pow 2))
  have h3c : Continuous (fun z => d.p z*((d.A z)^2+(d.B z)^2)) :=
    d.sp.continuous.mul ((d.smooth_A.continuous.pow 2).add (d.smooth_B.continuous.pow 2))
  have h3 : Integrable (fun z => d.p z*((d.A z)^2+(d.B z)^2)) (rectangleMeasure d.Lx d.Ly) :=
    continuous_rect_integrable d.Lx d.Ly
    (fun x y => d.p (x,y)*((d.A (x,y))^2+(d.B (x,y))^2)) h3c
  have hb := integral_mono (h1.sub h2) h3 (fun z => by
    have he : (partialY d.p z)^2/(d.p z/(d.eta z.2)^2)=d.p z*(d.B z)^2 := by
      rcases z with ⟨x,y⟩
      rw [TorusLSVData.B,d.g_formula]
      field_simp [ne_of_gt (d.pp (x,y)),ne_of_gt (d.peta y)]
      <;> ring
    have hh := fisher_dual_pointwise (d.p z/(d.eta z.2)^2) (partialY d.p z) (ψ z)
      (div_pos (d.pp z) (sq_pos_of_pos (d.peta z.2)))
    rw [he] at hh
    change 2*(partialY d.p z*ψ z)-(d.p z/(d.eta z.2)^2)*(ψ z)^2≤
      d.p z*((d.A z)^2+(d.B z)^2)
    nlinarith [mul_nonneg (d.pp z).le (sq_nonneg (d.A z))])
  simp only [Pi.sub_apply] at hb
  erw [integral_sub h1 h2,integral_const_mul] at hb
  have he := rectIntegral_eq_product_integral d.Lx d.Ly _ h3c
  change d.dissipation=∫ z, d.p z*((d.A z)^2+(d.B z)^2) ∂rectangleMeasure d.Lx d.Ly at he
  rw [← he] at hb
  linarith
end TorusLSVData
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- An integrated dissipation bound is DERIVED from the actual entropy steps
and source budgets. It is not a new hypothesis on the limiting solution. -/
theorem actual_dissipation_sum_budget (hg : g.SmoothFactorTimeProfile) :
    ∃ B : ℝ, 0≤B ∧ ∀ n,
      (∑ j : Fin (n+1), g.tau (n+1)*((S.trajectory n).D j.succ).dissipation)≤B := by
  obtain ⟨C,hC,hb⟩ := S.actual_entropy_total_budget hg
  let c := (1-g.rhoStar)/8
  have hc : 0<c := div_pos (sub_pos.mpr g.rhoStar_lt_one) (by norm_num)
  refine ⟨C/c,div_nonneg hC hc.le,?_⟩
  intro n
  have hh := hb n
  have hs : 0≤∑ j : Fin (n+1), g.tau (n+1)*|((S.trajectory n).D j.succ).entropySource g.rhoStar| :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (g.tau_positive _ (Nat.succ_pos n)).le (abs_nonneg _))
  simp_rw [abs_of_nonneg ((S.trajectory n).D _).dissipation_nonnegative] at hh
  apply (le_div_iff₀ hc).mpr
  change _+c*_≤C at hh
  linarith
end SelectedFiniteDensitySequence
end
end LSV
