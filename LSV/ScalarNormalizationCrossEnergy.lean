import LSV.ScalarNormalizationGridRefinement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def scalarNormalizationCrossEnergy (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n m : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarNormalizationStepField hT n t z-d.scalarNormalizationStepField hT m t z)^2*
    extendedFactorDiffusion d.T d.amin d.a (t,z (scalarTimeClamp d.T hT t))

theorem scalarNormalizationCrossEnergy_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n m : ℕ) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarNormalizationCrossEnergy hT n m p.1 p.2) := by
  apply (((d.scalarNormalizationStepField_measurable hT n).sub
    (d.scalarNormalizationStepField_measurable hT m)).pow_const 2).mul
  exact (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
    (measurable_fst.prodMk (by fun_prop))

theorem scalarNormalizationCrossEnergy_le (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n m : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarNormalizationCrossEnergy hT n m t z≤
      2*d.scalarNormalizationEnergyError hT n t z+2*d.scalarNormalizationEnergyError hT m t z := by
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (t,z (scalarTimeClamp d.T hT t))
  have hs : (d.scalarNormalizationStepField hT n t z-d.scalarNormalizationStepField hT m t z)^2≤
      2*(d.scalarNormalizationStepField hT n t z-d.scalarNormalizationReal hT t z)^2+
      2*(d.scalarNormalizationStepField hT m t z-d.scalarNormalizationReal hT t z)^2 := by
    nlinarith [sq_nonneg (d.scalarNormalizationStepField hT n t z+
      d.scalarNormalizationStepField hT m t z-2*d.scalarNormalizationReal hT t z)]
  simpa only [scalarNormalizationCrossEnergy,scalarNormalizationEnergyError,add_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right hs (d.amin_pos.le.trans ha.1)

theorem scalarNormalizationCrossEnergy_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n m : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤d.scalarNormalizationCrossEnergy hT n m t z ∧
    d.scalarNormalizationCrossEnergy hT n m t z≤16*d.amin⁻¹*d.amax := by
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (t,z (scalarTimeClamp d.T hT t))
  refine ⟨mul_nonneg (sq_nonneg _) (d.amin_pos.le.trans ha.1),?_⟩
  have hn := (d.scalarNormalizationEnergyError_bounds hT n t z).2
  have hm := (d.scalarNormalizationEnergyError_bounds hT m t z).2
  have he := d.scalarNormalizationCrossEnergy_le hT n m t z
  nlinarith

theorem scalarNormalizationCrossEnergy_integrable_time (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n m : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    IntegrableOn (fun t => d.scalarNormalizationCrossEnergy hT n m t z) (Ioc 0 d.T) := by
  apply Integrable.mono' (integrable_const (16*d.amin⁻¹*d.amax))
    (((d.scalarNormalizationCrossEnergy_measurable hT n m).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all _ (fun t => by
    change ‖d.scalarNormalizationCrossEnergy hT n m t z‖≤16*d.amin⁻¹*d.amax
    rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationCrossEnergy_bounds hT n m t z).1]
    exact (d.scalarNormalizationCrossEnergy_bounds hT n m t z).2)

theorem scalarNormalizationCrossEnergy_integral_le (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n m : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    (∫ t in Ioc 0 d.T,d.scalarNormalizationCrossEnergy hT n m t z)≤
      2*(∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT n t z)+
      2*(∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT m t z) := by
  have hn := (d.scalarNormalizationEnergyError_integrable_time hT n z).const_mul 2
  have hm := (d.scalarNormalizationEnergyError_integrable_time hT m z).const_mul 2
  have h := integral_mono_ae (d.scalarNormalizationCrossEnergy_integrable_time hT n m z)
    (hn.add hm) (ae_of_all _ (fun t => d.scalarNormalizationCrossEnergy_le hT n m t z))
  simpa only [Pi.add_apply,integral_add hn hm,integral_const_mul] using h

theorem scalarNormalizationEnergyError_integrable_law (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    Integrable (fun z => ∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT n t z)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
  apply Integrable.mono' (integrable_const (4*d.amin⁻¹*d.amax*d.T))
    (d.scalarNormalizationEnergyError_measurable hT n).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationEnergyError_integral_bounds hT n z).1]
    exact (d.scalarNormalizationEnergyError_integral_bounds hT n z).2)

theorem scalarNormalizationCrossEnergy_integrable_law (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n m : ℕ) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    Integrable (fun z => ∫ t in Ioc 0 d.T,d.scalarNormalizationCrossEnergy hT n m t z)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
  apply Integrable.mono' (((d.scalarNormalizationEnergyError_integrable_law hT n P).const_mul 2).add
    ((d.scalarNormalizationEnergyError_integrable_law hT m P).const_mul 2))
    (d.scalarNormalizationCrossEnergy_measurable hT n m).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun t =>
      (d.scalarNormalizationCrossEnergy_bounds hT n m t z).1))]
    exact d.scalarNormalizationCrossEnergy_integral_le hT n m z)

theorem scalarNormalizationCrossEnergy_expectation_le (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n m : ℕ) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    (∫ z, (∫ t in Ioc 0 d.T,d.scalarNormalizationCrossEnergy hT n m t z) ∂(P:Measure _))≤
      2*(∫ z, (∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT n t z) ∂(P:Measure _))+
      2*(∫ z, (∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT m t z) ∂(P:Measure _)) := by
  have hn := (d.scalarNormalizationEnergyError_integrable_law hT n P).const_mul 2
  have hm := (d.scalarNormalizationEnergyError_integrable_law hT m P).const_mul 2
  have h := integral_mono_ae (d.scalarNormalizationCrossEnergy_integrable_law hT n m P)
    (hn.add hm) (ae_of_all _ (fun z => d.scalarNormalizationCrossEnergy_integral_le hT n m z))
  simpa only [Pi.add_apply,integral_add hn hm,integral_const_mul] using h

theorem scalarNormalizationCrossEnergy_cauchy (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    ∀ ε>0, ∃ N, ∀ n≥N, ∀ m≥N,
      (∫ z, (∫ t in Ioc 0 d.T,d.scalarNormalizationCrossEnergy hT.le n m t z) ∂(P:Measure _))<ε := by
  intro ε hε
  have hlim := d.scalarNormalizationStepField_energy_tendsto hT L hL P
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε/4) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  have h := d.scalarNormalizationCrossEnergy_expectation_le hT.le n m P
  have hn' := hN n hn
  have hm' := hN m hm
  linarith

end OriginalLSVCoefficientValues
end
end LSV
