import LSV.ScalarWeakSquareBudget
import LSV.ScalarGaussianSquareBudget
import LSV.ScalarOccupationMeasure

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- The selected L1 representative and its Fubini marginal give a genuinely
measurable scalar density, not just a separately chosen version at each time. -/
theorem weakDensity_stronglyMeasurable (d : SmoothPeriodicScalarInput) :
    StronglyMeasurable d.weakDensity := by
  have hmap : Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1,(w.2,w.1.2))) := by fun_prop
  exact ((Lp.stronglyMeasurable d.selectedLimit.density).comp_measurable hmap).integral_prod_right'

theorem densityKernelIntegral_stronglyMeasurable (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) :
    StronglyMeasurable (fun tx : ℝ × ℝ =>
      ∫ y in Icc 0 d.L, d.weakDensity (tx.1,y)*K.value (tx.2-y)) := by
  have hq := d.weakDensity_stronglyMeasurable.comp_measurable
    (show Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) by fun_prop)
  have hK : StronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => K.value (w.1.2-w.2)) :=
    (K.smooth.continuous.comp (continuous_fst.snd.sub continuous_snd)).stronglyMeasurable
  exact (hq.mul hK).integral_prod_right'

/-- Fubini produces a legitimate common a.e. time-space identity from the
testwise occupation formulas. No uncountable intersection of full sets is used. -/
theorem smoothedDensity_occupation_sections (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedDensity K t x=∫ y in Icc 0 d.L, d.weakDensity (t,y)*K.value (x-y) := by
  have hm : MeasurableSet {tx : ℝ × ℝ | d.smoothedDensity K tx.1 tx.2=
      ∫ y in Icc 0 d.L, d.weakDensity (tx.1,y)*K.value (tx.2-y)} :=
    measurableSet_eq_fun (d.smoothedDensity_joint_continuous K).measurable
      (d.densityKernelIntegral_stronglyMeasurable K).measurable
  apply (Measure.ae_ae_comm hm).mpr
  exact ae_of_all _ (fun x => d.smoothedDensity_occupation K x)

/-- A square bound uniform in the Gaussian smoothing parameter, proved for
the SAME constructed law. The constant is still for a fixed scalar problem. -/
theorem gaussian_smoothed_square_uniform (d : SmoothPeriodicScalarInput) :
    ∃ C : ℝ, 0≤C ∧ ∀ ε : ℝ, ∀ he : 0<ε,
      (∫ tx, (d.smoothedDensity (ScalarPeriodicKernel.gaussian d.L ε d.hL he)
        tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C := by
  obtain ⟨C,hC,hs,hb⟩ := d.weakDensity_square_budget
  have hle : d.scalarOccupationBase≤volume.prod (volume.restrict (Icc 0 d.L)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hsq := hs.mono_measure hle
  have htotal : (∫ tx, (d.weakDensity tx)^2 ∂d.scalarOccupationBase)≤C :=
    (integral_mono_measure hle (ae_of_all _ (fun _ => sq_nonneg _)) hs).trans hb
  refine ⟨C,hC,?_⟩
  intro ε he
  let K := ScalarPeriodicKernel.gaussian d.L ε d.hL he
  have hsm : Integrable (fun tx : ℝ × ℝ => (d.smoothedDensity K tx.1 tx.2)^2)
      d.scalarOccupationBase :=
    continuous_rect_integrable d.T d.L (fun t x => (d.smoothedDensity K t x)^2)
      ((d.smoothedDensity_joint_continuous K).pow 2)
  have hsec : (fun t => ∫ x in Icc 0 d.L, (d.smoothedDensity K t x)^2) ≤ᵐ[compactTimeMeasure d.T]
      (fun t => ∫ y in Icc 0 d.L, (d.weakDensity (t,y))^2) := by
    filter_upwards [d.smoothedDensity_occupation_sections K,
      d.weakDensity_compact_integrable.prod_right_ae,hsq.prod_right_ae] with t ht hti hts
    have hid : (∫ x in Icc 0 d.L, (d.smoothedDensity K t x)^2)=
        ∫ x in Icc 0 d.L, (∫ y in Icc 0 d.L, periodicGaussian d.L ε (x-y)*d.weakDensity (t,y))^2 := by
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ (fun y => mul_comm _ _)
    rw [hid]
    exact (periodicGaussian_convolution_square d.L ε d.hL he _ hti hts).2
  have hint := integral_mono_ae hsm.integral_prod_left hsq.integral_prod_left hsec
  change (∫ tx, (d.smoothedDensity K tx.1 tx.2)^2
    ∂(compactTimeMeasure d.T).prod (volume.restrict (Icc 0 d.L)))≤C
  rw [integral_prod _ hsm]
  have hte := integral_prod (fun tx => (d.weakDensity tx)^2) hsq
  exact hint.trans (hte ▸ htotal)

end SmoothPeriodicScalarInput
end
end LSV
