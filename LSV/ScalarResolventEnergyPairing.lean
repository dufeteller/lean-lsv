import LSV.ScalarResolventTimeField
import LSV.ScalarResolventDensityEnergy

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The two orientations of the one-sided kernel add to twice the symmetric
kernel away from the diagonal. The diagonal cannot be ignored for an
arbitrary atomic measure, so the hypothesis is explicit. -/
theorem scalarResolventFeature_reverse (x y : ℝ) (hne : x ≠ y) :
    scalarResolventFeature y x =
      2*scalarResolventKernel (y-x)-scalarResolventFeature x y := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · simp only [scalarResolventFeature, ite_eq_left hxy.le, ite_eq_right (not_le.mpr hxy),
      scalarResolventKernel, abs_of_pos (sub_pos.mpr hxy)]
    rw [neg_sub]
    ring
  · simp only [scalarResolventFeature, ite_eq_right (not_le.mpr hyx), ite_eq_left hyx.le,
      scalarResolventKernel, abs_of_neg (sub_neg.mpr hyx)]
    ring_nf

/-- For an actual density, the adjoint of the explicit time field is u-u'.
The only exceptional spatial point in the kernel identity is Lebesgue-null. -/
theorem scalarResolvent_density_transport
    (μ : ProbabilityMeasure ℝ) (p : ℝ → ℝ) (hp : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hi : Integrable p)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ))
    (y : ℝ) :
    (∫ x, scalarResolventFeature y x*p x) = scalarResolventTransportPotential μ y := by
  have hK : Integrable (fun x => scalarResolventKernel (y-x)*p x) := by
    simpa [Function.comp_def, mul_comm] using hi.mul_bdd
      (scalarResolventKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ (fun x => by
        change ‖scalarResolventKernel (y-x)‖ ≤ (1/2:ℝ)
        rw [Real.norm_eq_abs,abs_of_nonneg (scalarResolventKernel_bounds _).1]
        exact (scalarResolventKernel_bounds _).2))
  have hG : Integrable (fun x => scalarResolventFeature x y*p x) := by
    simpa [Function.comp_def, mul_comm] using hi.mul_bdd
      (scalarResolventFeature_measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ (fun x => by
        change ‖scalarResolventFeature x y‖ ≤ (1:ℝ)
        rw [Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
        exact (scalarResolventFeature_bounds _ _).2))
  have hrev : (fun x => scalarResolventFeature y x*p x) =ᵐ[volume]
      (fun x => 2*(scalarResolventKernel (y-x)*p x)-scalarResolventFeature x y*p x) := by
    filter_upwards [volume.ae_ne y] with x hx
    rw [scalarResolventFeature_reverse x y hx]
    ring
  rw [integral_congr_ae hrev,integral_sub (hK.const_mul 2) hG,integral_const_mul]
  have hu : scalarResolventPotential μ y = ∫ x,scalarResolventKernel (y-x)*p x := by
    unfold scalarResolventPotential
    rw [← hμ,integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp0)]
    simp only [mul_comm]
  have hg : scalarResolventFeaturePotential μ y = ∫ x,scalarResolventFeature x y*p x := by
    unfold scalarResolventFeaturePotential
    rw [← hμ,integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp0)]
    simp only [mul_comm]
  rw [← hu,← hg]
  dsimp [scalarResolventTransportPotential,scalarResolventPotentialGradient]
  ring

/-- The energy source is exactly twice the pairing of the actual time field
with the density difference. This is a spatial identity, not a time chain
rule; the latter is still needed to obtain the evolution of the energy. -/
theorem scalarResolventTimeField_energy_pairing
    (μ ν : ProbabilityMeasure ℝ) (p r f : ℝ → ℝ)
    (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ x, 0 ≤ p x) (hr0 : ∀ x, 0 ≤ r x)
    (hpi : Integrable p) (hri : Integrable r)
    (hp2 : MemLp p 2 volume) (hr2 : MemLp r 2 volume)
    (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ))
    (hν : volume.withDensity (fun x => ENNReal.ofReal (r x)) = (ν : Measure ℝ)) :
    2*(∫ x, scalarResolventTimeField f x*(p x-r x)) =
      ∫ x, f x*(scalarResolventTransportPotential μ x-
        scalarResolventTransportPotential ν x-(p x-r x)) := by
  let w := fun x => p x-r x
  have hw : Integrable w := hpi.sub hri
  have hw2 : MemLp w 2 volume := hp2.sub hr2
  have hG := scalarResolventAdjoint_test_integrable f w hf hw
  have hfw : Integrable (fun x => f x*w x) := hf2.integrable_mul hw2
  have hH (y : ℝ) : (∫ x,scalarResolventFeature y x*w x) =
      scalarResolventTransportPotential μ y-scalarResolventTransportPotential ν y := by
    have hib (s : ℝ → ℝ) (hs : Integrable s) :
        Integrable (fun x => scalarResolventFeature y x*s x) := by
      simpa [Function.comp_def, mul_comm] using hs.mul_bdd
        (scalarResolventFeature_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ (fun x => by
          change ‖scalarResolventFeature y x‖ ≤ (1:ℝ)
          rw [Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
          exact (scalarResolventFeature_bounds _ _).2))
    simp only [w,mul_sub]
    rw [integral_sub (hib p hpi) (hib r hri),
      scalarResolvent_density_transport μ p hp hp0 hpi hμ,
      scalarResolvent_density_transport ν r hr hr0 hri hν]
  have he := scalarResolventAdjoint_pairing f w hf hw
  simp_rw [hH] at he
  have hfv : Integrable (fun x => f x*(scalarResolventTransportPotential μ x-
      scalarResolventTransportPotential ν x)) := hf2.integrable_mul
        ((scalarResolventTransportPotential_memLp_two μ).sub
          (scalarResolventTransportPotential_memLp_two ν))
  have hid : (fun x => scalarResolventTimeField f x*w x) =
      (fun x => (scalarResolventAdjoint f x*w x-f x*w x)/2) := by
    funext x
    dsimp [scalarResolventTimeField]
    ring
  change 2*(∫ x, scalarResolventTimeField f x*w x) =
    ∫ x,f x*(scalarResolventTransportPotential μ x-scalarResolventTransportPotential ν x-w x)
  rw [hid,integral_div,integral_sub hG hfw,he]
  have hd : (fun x => f x*(scalarResolventTransportPotential μ x-
      scalarResolventTransportPotential ν x-w x)) =
      (fun x => f x*(scalarResolventTransportPotential μ x-
        scalarResolventTransportPotential ν x)-f x*w x) := by
    funext x
    ring
  rw [hd,integral_sub hfv hfw]
  ring

end
end LSV
