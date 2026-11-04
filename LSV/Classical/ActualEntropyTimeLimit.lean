import LSV.ActualEntropyTimeLimit
import LSV.Classical.ActualConditionalEntropyLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualEntropyTimeIdentification

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def limitConditionalEntropy (L : S.StrongDensityLimit) (t : ℝ) : ℝ :=
  ∫ z, L.density (t,z)*Real.log (L.density (t,z)/g.q (t,z.1))
    ∂rectangleMeasure g.initial.Lx g.initial.Ly

/-- The scalar entropy in the actual discrete energy inequality converges
in L1(time) to the conditional entropy of the ACTUAL density limit. -/
theorem actual_conditional_entropy_time_L1 (L : S.StrongDensityLimit) :
    Integrable (S.limitConditionalEntropy L) (activeTimeMeasure g.T) ∧
      Tendsto (fun n => ∫ t,
        |S.entropy (L.index n) t-S.limitConditionalEntropy L t|
        ∂activeTimeMeasure g.T) atTop (𝓝 0) := by
  let μ := (activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly)
  let Fn := fun n => (S.trajectory (L.index n)).gridConditionalEntropyDensity
  let F := fun w : ℝ × (ℝ × ℝ) =>
    L.density w*Real.log (L.density w/g.q (w.1,w.2.1))
  have hm := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have he := S.actual_conditional_entropy_L1 L
  have hFn (n : ℕ) : Integrable (Fn n) μ :=
    ((S.trajectory (L.index n)).gridConditionalEntropyDensity_integrable).mono_measure
      (Measure.prod_mono Measure.restrict_le_self (le_refl _))
  have hF : Integrable F μ :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp he.1
  have hc : Tendsto (fun n => ∫ w, |Fn n w-F w| ∂μ) atTop (𝓝 0) := by
    convert he.2 using 1
    funext n
    have hi := hm.integral_comp' (fun w => |Fn n w-F w|)
    change (∫ w : (ℝ × ℝ) × ℝ, |Fn n (w.1.1,(w.1.2,w.2))-F (w.1.1,(w.1.2,w.2))|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)=_ at hi
    change (∫ w, |Fn n w-F w| ∂((activeTimeMeasure g.T).prod
      ((volume.restrict (Icc 0 g.initial.Lx)).prod (volume.restrict (Icc 0 g.initial.Ly)))))=_
    rw [← hi]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => by
      dsimp [Fn,F]
      rw [g.gridConditionalEntropyDensity_formula]
      rfl)
  have ht := marginal_L1_tendsto Fn F hFn hF hc
  refine ⟨hF.integral_prod_left,?_⟩
  have hn (n : ℕ) (t : ℝ) : (∫ z, Fn n (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)=S.entropy (L.index n) t :=
    (S.trajectory (L.index n)).gridEntropy_spatial_identification t
  simp_rw [hn] at ht
  exact ht

/-- The entropy-test convergence premise of the selected variational limit
is now discharged for the actual conditional entropy of the same limit. -/
theorem actual_entropy_time_test_limit (L : S.StrongDensityLimit)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) :
    Tendsto (fun n => -(∫ t, deriv (φ : ℝ → ℝ) t*S.entropy (L.index n) t))
      atTop (𝓝 (-(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t))) := by
  have he := S.actual_conditional_entropy_time_L1 L
  obtain ⟨K,hK⟩ := scalarCompactTest_lipschitz φ
  have hi (n : ℕ) : Integrable (S.entropy (L.index n)) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hd := φ.property.1.continuous_deriv (by simp : (1:ℕ∞)≤∞)
  have ht := l1_test_integral_tendsto (μ:=activeTimeMeasure g.T)
    (fun n => S.entropy (L.index n)) (S.limitConditionalEntropy L)
    (deriv (φ : ℝ → ℝ)) (K:ℝ) hi he.1 hd.measurable.aestronglyMeasurable
    K.coe_nonneg (ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using
      (norm_deriv_le_of_lipschitz hK : ‖deriv (φ : ℝ → ℝ) t‖≤(K:ℝ)))) he.2
  have hsupport : Function.support (deriv (φ : ℝ → ℝ)) ⊆ Icc 0 g.T :=
    (support_deriv_subset.trans hs).trans Ioo_subset_Icc_self
  have hlocal (F : ℝ → ℝ) : (∫ t, deriv (φ : ℝ → ℝ) t*F t)=
      ∫ t, F t*deriv (φ : ℝ → ℝ) t ∂activeTimeMeasure g.T := by
    simp_rw [mul_comm (deriv (φ : ℝ → ℝ) _) (F _)]
    rw [scalar_supported_integral_eq_interval F _ 0 g.T g.positive_T.le hsupport,
      intervalIntegral.integral_of_le g.positive_T.le]
    rfl
  simp_rw [hlocal]
  exact ht.neg

end ClassicalSelectedFiniteDensitySequence

end
end LSV
