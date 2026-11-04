import LSV.ScalarResolventFeatureIntegrals
import LSV.Core

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Product integrability on two infinite Lebesgue spaces follows from
the column mass one; finite-volume estimates are not used. -/
theorem scalarResolventFeature_weighted_integrable (f : ℝ → ℝ) (hf : Integrable f) :
    Integrable (fun z : ℝ × ℝ => scalarResolventFeature z.2 z.1 * f z.1)
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable
      (fun z : ℝ × ℝ => scalarResolventFeature z.2 z.1 * f z.1) (volume.prod volume) :=
    (scalarResolventFeature_measurable.comp measurable_swap).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_fst
  apply (integrable_prod_iff hm).mpr
  refine ⟨ae_of_all _ (fun s =>
    (scalarResolventFeature_column_integrable_mass s).1.mul_const (f s)), ?_⟩
  have he : (fun s => ∫ x, ‖scalarResolventFeature x s * f s‖) = fun s => ‖f s‖ := by
    funext s
    simp only [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
    rw [integral_mul_const, (scalarResolventFeature_column_integrable_mass s).2, one_mul]
  rw [he]
  exact hf.norm

/-- The one-sided exponential resolvent is an L2 contraction on R.
All row and column masses are computed; no operator bound is assumed. -/
theorem scalarResolventFeature_square_contraction (f : ℝ → ℝ)
    (hf : Integrable f) (hs : Integrable (fun s => f s ^ 2)) :
    Integrable (fun x => (∫ s, scalarResolventFeature x s * f s)^2) ∧
      (∫ x, (∫ s, scalarResolventFeature x s * f s)^2) ≤ ∫ s, f s^2 := by
  have hprod := scalarResolventFeature_weighted_integrable f hf
  have hsq := scalarResolventFeature_weighted_integrable (fun s => f s^2) hs
  have hmx (x : ℝ) : AEStronglyMeasurable (fun s => scalarResolventFeature x s) volume :=
    (scalarResolventFeature_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hib (x : ℝ) : Integrable (fun s => scalarResolventFeature x s * f s) := by
    simpa only [mul_comm] using hf.mul_bdd
      (hmx x)
      (ae_of_all _ (fun s => by
        change ‖scalarResolventFeature x s‖ ≤ (1:ℝ)
        rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
        exact (scalarResolventFeature_bounds _ _).2))
  have his (x : ℝ) : Integrable (fun s => scalarResolventFeature x s * f s^2) := by
    simpa only [mul_comm] using hs.mul_bdd
      (hmx x)
      (ae_of_all _ (fun s => by
        change ‖scalarResolventFeature x s‖ ≤ (1:ℝ)
        rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
        exact (scalarResolventFeature_bounds _ _).2))
  have hpoint (x : ℝ) : (∫ s, scalarResolventFeature x s * f s)^2 ≤
      ∫ s, scalarResolventFeature x s * f s^2 := by
    have hh := weighted_cauchy_schwarz (μ := volume) (scalarResolventFeature x)
      (fun _ => (1:ℝ)) f (ae_of_all _ (fun s => (scalarResolventFeature_bounds x s).1))
      (by simpa using (scalarResolventFeature_row_integrable_mass x).1)
      (by simpa using hib x) (his x)
    simpa only [one_pow, mul_one, (scalarResolventFeature_row_integrable_mass x).2, one_mul] using hh
  have hout : Integrable (fun x => (∫ s, scalarResolventFeature x s * f s)^2) := by
    apply hsq.integral_prod_right.mono' (hprod.integral_prod_right.aestronglyMeasurable.pow 2)
    exact ae_of_all _ (fun x => by
      change ‖(∫ s, scalarResolventFeature x s * f s)^2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (∫ s, scalarResolventFeature x s * f s))]
      exact hpoint x)
  refine ⟨hout, ?_⟩
  have hb := integral_mono hout hsq.integral_prod_right hpoint
  have he : (∫ x, (∫ s, scalarResolventFeature x s * f s^2)) = ∫ s, f s^2 := by
    rw [← integral_integral_swap hsq]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by
      dsimp only
      rw [integral_mul_const, (scalarResolventFeature_column_integrable_mass s).2, one_mul])
  exact hb.trans_eq he

/-- The energy controls the L2 norm of the difference of the actual
potentials, for any two probability laws, including singular ones. -/
theorem scalarResolventEnergy_controls_potential (μ ν : ProbabilityMeasure ℝ) :
    Integrable (fun x => (scalarResolventPotential μ x - scalarResolventPotential ν x)^2) ∧
      (∫ x, (scalarResolventPotential μ x - scalarResolventPotential ν x)^2) ≤
        scalarResolventEnergy μ ν := by
  let f := fun s => scalarResolventFeaturePotential μ s - scalarResolventFeaturePotential ν s
  have hf : Integrable f := (scalarResolventFeaturePotential_integrable_mass μ).1.sub
    (scalarResolventFeaturePotential_integrable_mass ν).1
  have hs : Integrable (fun s => f s^2) := (scalarResolventEnergy_square μ ν).1
  have he (x : ℝ) : (∫ s, scalarResolventFeature x s * f s) =
      scalarResolventPotential μ x - scalarResolventPotential ν x := by
    simp only [f, mul_sub]
    rw [integral_sub (scalarResolventPotential_feature μ x).1 (scalarResolventPotential_feature ν x).1,
      (scalarResolventPotential_feature μ x).2, (scalarResolventPotential_feature ν x).2]
  have hh := scalarResolventFeature_square_contraction f hf hs
  simp_rw [he] at hh
  exact ⟨hh.1, hh.2.trans_eq (scalarResolventEnergy_square μ ν).2.symm⟩

end
end LSV
