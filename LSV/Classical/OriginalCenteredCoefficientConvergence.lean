import LSV.Classical.OriginalCenteredCoefficientMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The common occupation reference measure is precisely Lebesgue measure
restricted in time. Spatial coefficients retain both price and factor variables. -/
theorem compactTime_prod_volume (T : ℝ) :
    (compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))=
      volume.restrict {w : ℝ×(ℝ×ℝ) | w.1∈Icc 0 T} := by
  change (volume.restrict (Icc 0 T)).prod volume=_
  calc
    _=(volume.prod (volume : Measure (ℝ×ℝ))).restrict (Icc 0 T ×ˢ univ) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (ℝ×ℝ))) (Icc 0 T) univ)
    _=_ := by congr 1; ext w; simp

theorem compactTime_prod_factor_volume (T : ℝ) :
    (compactTimeMeasure T).prod (volume : Measure ℝ)=
      volume.restrict {w : ℝ×ℝ | w.1∈Icc 0 T} := by
  change (volume.restrict (Icc 0 T)).prod volume=_
  calc
    _=(volume.prod (volume : Measure ℝ)).restrict (Icc 0 T ×ˢ univ) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ)) (Icc 0 T) univ)
    _=_ := by congr 1; ext w; simp

/-- Inserting an unused price coordinate preserves almost-everywhere
statements, including the exceptional sets in time of Borel coefficients. -/
theorem factor_statement_lift (T : ℝ) (P : ℝ×ℝ→Prop)
    (h : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 T},P z) :
    ∀ᵐ w ∂((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))),P (w.1,w.2.2) := by
  have hq := MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (compactTimeMeasure T)).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hh : ∀ᵐ z ∂((compactTimeMeasure T).prod (volume : Measure ℝ)),P z := by
    rwa [compactTime_prod_factor_volume]
  exact hq.ae hh

namespace OriginalLSVCoefficientValues

/-- The four original weights, in the same physical coordinates as the
common limiting density. -/
def primitiveWeight (d : OriginalLSVCoefficientValues) (i : Fin 4)
    (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ![Real.exp (d.ell w),(Real.exp (d.ell w))⁻¹,(d.eta (w.1,w.2.2))⁻¹,d.b (w.1,w.2.2)] i

theorem primitiveWeight_measurable (d : OriginalLSVCoefficientValues) (i : Fin 4) :
    Measurable (d.primitiveWeight i) := by
  fin_cases i
  · exact d.ell_measurable.exp
  · exact d.ell_measurable.exp.inv
  · exact (d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).inv
  · exact d.b_measurable.comp (measurable_fst.prodMk measurable_snd.snd)

/-- Almost-everywhere convergence of the actual unbounded primitive
weights, on the common reference cylinder. No regularity in time is added. -/
theorem centeredPrimitiveWeight_ae_tendsto (d : OriginalLSVCoefficientValues)
    (i : Fin 4) :
    ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
      Tendsto (fun n=>d.centeredPrimitiveWeight i n w) atTop (𝓝 (d.primitiveWeight i w)) := by
  have hv := (originalLogVarianceApproximation_properties d.T d.ell
    d.ell_measurable d.ell_subquadratic).2.2.2.2.2
  rw [←compactTime_prod_volume] at hv
  have he := factor_statement_lift d.T _
    (originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos d.eta
      d.eta_measurable d.eta_bounds d.eta_inverse_growth).2.2.2.2
  have hb := factor_statement_lift d.T _
    (originalDriftApproximation_properties d.T d.b d.b_measurable d.b_growth
      d.Cd d.Cd_nonneg d.b_one_sided).2.2.2.2
  have ht : ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),w.1∈Icc 0 d.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hv,he,hb,ht] with w hv he hb ht
  fin_cases i
  · change Tendsto (fun n=>d.centeredPrimitiveWeight 0 n w) atTop (𝓝 (Real.exp (d.ell w)))
    have hid (n : ℕ) := (d.centeredPrimitiveWeight_identification n w).1
    simpa only [hid] using hv.2
  · change Tendsto (fun n=>d.centeredPrimitiveWeight 1 n w) atTop (𝓝 (Real.exp (d.ell w))⁻¹)
    have hid (n : ℕ) := (d.centeredPrimitiveWeight_identification n w).2.1
    simpa only [hid] using hv.2.inv₀ (Real.exp_ne_zero _)
  · change Tendsto (fun n=>d.centeredPrimitiveWeight 2 n w) atTop (𝓝 (d.eta (w.1,w.2.2))⁻¹)
    have hid (n : ℕ) := (d.centeredPrimitiveWeight_identification n w).2.2.1
    simpa only [hid] using he.inv₀ (ne_of_gt (d.eta_bounds w.1 ht w.2.2).1)
  · change Tendsto (fun n=>d.centeredPrimitiveWeight 3 n w) atTop (𝓝 (d.b (w.1,w.2.2)))
    have hid (n : ℕ) := (d.centeredPrimitiveWeight_identification n w).2.2.2
    simpa only [hid] using hb

end OriginalLSVCoefficientValues
end
end LSV
