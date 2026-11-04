import LSV.ActualFactorFisherCoefficients
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualDensitySpatialWeakDerivatives

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarCurve

def timeFactorInverseWeight (g : ClassicalPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  ((g.timeEta (w.1,w.2.2))^2)⁻¹

theorem timeFactorInverseWeight_continuous (g : ClassicalPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) : Continuous g.timeFactorInverseWeight :=
  (((hg.eta.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).pow 2).inv₀
    (fun w => pow_ne_zero _ (ne_of_gt ((g.coeff w.1).peta w.2.2))))
end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def factorInverseDensity (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun j : Fin (n+1) =>
    ((S.trajectory n).D j.succ).p w.2/(((S.trajectory n).D j.succ).eta w.2.2)^2) w.1

def limitFactorInverseDensity (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.timeFactorInverseWeight w*L.density w

theorem factorInverseDensity_sampling (n : ℕ) (w : ℝ × (ℝ × ℝ)) :
    S.factorInverseDensity n w=(S.trajectory n).gridSampledProduct g.timeFactorInverseWeight w.1 w.2 := by
  unfold factorInverseDensity PeriodicScalarGrid.FiniteFourierTrajectory.gridSampledProduct
  change finiteCellStep (g.tau (n+1)) _ w.1=finiteCellStep (g.tau (n+1)) _ w.1
  congr 1
  funext j
  have ht : ((j.val:ℝ)+1)*g.tau (n+1)=g.time (n+1) j.succ := by
    simp only [ClassicalPeriodicScalarCurve.time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  change ((S.trajectory n).D j.succ).p w.2/(((S.trajectory n).D j.succ).eta w.2.2)^2=
    g.timeFactorInverseWeight (((j.val:ℝ)+1)*g.tau (n+1),w.2)*((S.trajectory n).D j.succ).p w.2
  rw [ht,(S.trajectory n).candidate_eq j]
  change _=(((g.coeff (g.time (n+1) j.succ)).eta w.2.2)^2)⁻¹*_
  rw [div_eq_mul_inv,mul_comm]
  rfl

theorem factorInverseDensity_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.factorInverseDensity n) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
  have hi := g.continuous_sampled_product_integrable g.timeFactorInverseWeight
    (g.timeFactorInverseWeight_continuous hg) (n+1) (Nat.succ_pos n) n
    (diagonalPenalty n) (S.trajectory n)
  have he : S.factorInverseDensity n=(fun w => (S.trajectory n).gridSampledProduct g.timeFactorInverseWeight w.1 w.2) :=
    funext (S.factorInverseDensity_sampling n)
  rw [he]
  exact hi.mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))

/-- Actual factor inverse-Fisher weight convergence for the SAME p. Its
integrability and convergence are derived from the primitive coefficient
sampling, not assumed in the weak-dissipation representation. -/
theorem actual_factor_inverse_density_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitFactorInverseDensity L) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly, 0≤S.limitFactorInverseDensity L w) ∧
      Tendsto (fun j => ∫ w, |S.factorInverseDensity (L.index j) w-S.limitFactorInverseDensity L w|
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  have hh := S.sampled_products_L1_tendsto g.timeFactorInverseWeight
    (g.timeFactorInverseWeight_continuous hg) L.index L.strict_index.tendsto_atTop
    L.density (L1.integrable_coeFn L.density) L.support (S.density_limit_L1_integral _ _ L.strong)
  have hle : activeRectMeasure g.T g.initial.Lx g.initial.Ly≤
      volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    Measure.prod_mono Measure.restrict_le_self (le_refl _)
  refine ⟨hh.1.mono_measure hle,?_,?_⟩
  · filter_upwards [(S.actual_density_active_rect_L1 L).2.1] with w hw
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hw
  · have ht : Tendsto (fun j => ∫ w,
        |S.factorInverseDensity (L.index j) w-S.limitFactorInverseDensity L w|
        ∂volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) atTop (𝓝 0) := by
      simpa only [S.factorInverseDensity_sampling,limitFactorInverseDensity] using hh.2
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ ht
    intro j
    have hi := g.continuous_sampled_product_integrable g.timeFactorInverseWeight
      (g.timeFactorInverseWeight_continuous hg) (L.index j+1) (Nat.succ_pos _) (L.index j)
      (diagonalPenalty _) (S.trajectory (L.index j))
    have he : S.factorInverseDensity (L.index j)=
        (fun w => (S.trajectory (L.index j)).gridSampledProduct g.timeFactorInverseWeight w.1 w.2) :=
      funext (S.factorInverseDensity_sampling _)
    exact integral_mono_measure hle (ae_of_all _ (fun _ => abs_nonneg _))
      (by rw [he]; exact (hi.sub hh.1).abs)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
