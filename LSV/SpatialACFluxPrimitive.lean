import LSV.SpatialACFluxTest

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LSV
noncomputable section
namespace SpatialACFluxTest
variable {R : ℝ} (Φ : SpatialACFluxTest R)

/-- Time-dependent generator pairing for the actual signed fluxes. -/
def generatorSource (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ) (s : ℝ) : ℝ :=
  ∫ z,∑ i : Fin 4,Φ.generatorTest i (s,z)*F i (s,z)

theorem fixed_source_integrable (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ)
    (hF : ∀ i,Integrable (F i) ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ))))
    (r : ℝ) (hr : r∈Icc 0 R) :
    IntervalIntegrable (fun s=>Φ.source F r s) volume 0 R := by
  have hi:=spatialFluxGeneratorPairing_integrable
    ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ))) F hF
    (fun z=>Φ.rate (r,z)) (Φ.rate_smooth r hr) Φ.bound Φ.bound_nonnegative (Φ.rate_bound r hr)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hr.1.trans hr.2)]
  exact hi.integral_prod_left

theorem generatorSource_integrable (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ)
    (hF : ∀ i,Integrable (F i) ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ)))) :
    Integrable (Φ.generatorSource F) (volume.restrict (Ioc 0 R)) := by
  have hi (i : Fin 4) : Integrable (fun w=>Φ.generatorTest i w*F i w)
      ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ))):=by
    apply (hF i).bdd_mul (Φ.generatorTest_measurable i).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    simpa only [Real.norm_eq_abs] using Φ.generatorTest_bound i w.1 ⟨hw.1.le,hw.2⟩ w.2
  exact (integrable_finsetSum Finset.univ (fun i _=>hi i)).integral_prod_left

/-- The generator changes in time by its genuine integrated rate. The
identity is obtained from the six scalar primitives and Fubini, with no
time derivative of any coefficient or flux. -/
theorem generatorSource_primitive (F : Fin 4→ℝ×(ℝ×ℝ)→ℝ)
    (hF : ∀ i,Integrable (F i) ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ)))) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 R),
      Φ.generatorSource F s=
        (∫ z,∑ i : Fin 4,Φ.generatorTest i (0,z)*F i (s,z))+
          ∫ r in 0..s,Φ.source F r s := by
  have hSlices : ∀ᵐ s ∂volume.restrict (Ioc 0 R),∀ i : Fin 4,
      Integrable (fun z=>F i (s,z)) volume:=
    Filter.eventually_all.mpr (fun i=>(hF i).prod_right_ae)
  filter_upwards [hSlices,ae_restrict_mem measurableSet_Ioc] with s hs hst
  have hs' : s∈Icc 0 R:=⟨hst.1.le,hst.2⟩
  have h0 : (0:ℝ)∈Icc 0 R:=⟨le_rfl,hst.1.le.trans hst.2⟩
  have hi0 (i : Fin 4) : Integrable (fun z=>Φ.generatorTest i (0,z)*F i (s,z)) volume:=by
    apply (hs i).bdd_mul (((Φ.generatorTest_measurable i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs,Function.comp_apply,id_eq] using Φ.generatorTest_bound i 0 h0 z)
  have hiRate (i : Fin 4) : Integrable (fun w : ℝ×(ℝ×ℝ)=>Φ.generatorRate i w*F i (s,w.2))
      ((volume.restrict (Ioc 0 s)).prod (volume : Measure (ℝ×ℝ))):=by
    have hiBase : Integrable (fun w : ℝ×(ℝ×ℝ)=>F i (s,w.2))
        ((volume.restrict (Ioc 0 s)).prod (volume : Measure (ℝ×ℝ))):=by
      simpa only [one_mul] using (integrable_const (1:ℝ) : Integrable (fun _ : ℝ=>(1:ℝ))
        (volume.restrict (Ioc 0 s))).mul_prod (hs i)
    apply hiBase.bdd_mul (Φ.generatorRate_measurable i).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    simpa only [Real.norm_eq_abs] using Φ.generatorRate_bound i w.1 ⟨hw.1.le,hw.2.trans hst.2⟩ w.2
  apply integrable_time_primitive _ _ _ (integrable_finsetSum Finset.univ (fun i _=>hi0 i)) s hst.1.le
    (integrable_finsetSum Finset.univ (fun i _=>hiRate i))
  intro z
  have hi (i : Fin 4) : IntervalIntegrable (fun r=>Φ.generatorRate i (r,z)*F i (s,z)) volume 0 s:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.1.le]
    apply (integrable_const (Φ.bound*|F i (s,z)|)).mono'
      ((((Φ.generatorRate_measurable i).comp (measurable_id.prodMk measurable_const)).mul_const _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [Real.norm_eq_abs,abs_mul,Function.comp_apply,id_eq]
    exact mul_le_mul_of_nonneg_right (Φ.generatorRate_bound i r ⟨hr.1.le,hr.2.trans hst.2⟩ z) (abs_nonneg _)
  rw [intervalIntegral.integral_finsetSum (fun i _=>hi i),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_mul_const,Φ.generator_primitive s hs' i z]
  ring

end SpatialACFluxTest
end
end LSV
