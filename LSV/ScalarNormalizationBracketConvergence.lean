import LSV.ScalarNormalizationTimeCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem scalarNormalizationEnergyDensity_integrable (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    IntegrableOn (fun s => d.scalarNormalizationEnergyDensity hT n s z) (Ioc 0 t) := by
  apply Integrable.mono' (integrable_const (d.amin⁻¹*d.amax))
    (((d.scalarNormalizationEnergyDensity_measurable hT n).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all _ (fun s => by
    change ‖d.scalarNormalizationEnergyDensity hT n s z‖≤d.amin⁻¹*d.amax
    rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationEnergyDensity_bounds hT n s z).1]
    exact (d.scalarNormalizationEnergyDensity_bounds hT n s z).2)

theorem scalarNormalizationTimeCompensator_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (t : Icc (0:ℝ) d.T) :
    Measurable (d.scalarNormalizationTimeCompensator hT.le n t) := by
  have he : d.scalarNormalizationTimeCompensator hT.le n t=
      (fun z => ∫ s in Ioc 0 t.1,d.scalarNormalizationEnergyDensity hT.le n s z) :=
    funext (d.scalarNormalizationTimeCompensator_integral hT n t)
  rw [he]
  exact (d.scalarNormalizationEnergyDensity_measurable hT.le n).stronglyMeasurable.integral_prod_left'.measurable

theorem scalarNormalizationTimeCompensator_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤d.scalarNormalizationTimeCompensator hT.le n t z ∧
      d.scalarNormalizationTimeCompensator hT.le n t z≤d.amin⁻¹*d.amax*d.T := by
  rw [d.scalarNormalizationTimeCompensator_integral hT n t z]
  refine ⟨integral_nonneg (fun s => (d.scalarNormalizationEnergyDensity_bounds hT.le n s z).1),?_⟩
  have hb := integral_mono_ae (d.scalarNormalizationEnergyDensity_integrable hT.le n t z)
    (integrable_const (d.amin⁻¹*d.amax))
    (ae_of_all _ (fun s => (d.scalarNormalizationEnergyDensity_bounds hT.le n s z).2))
  have he : (∫ s in Ioc 0 t.1, (d.amin⁻¹*d.amax))=d.amin⁻¹*d.amax*t.1 := by
    simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal t.2.1,mul_comm]
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left t.2.2
    (mul_nonneg (inv_nonneg.mpr d.amin_pos.le) (d.amin_pos.le.trans d.amin_le_amax)))

theorem scalarNormalizationTimeCompensator_integrable (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (n : ℕ) (t : Icc (0:ℝ) d.T) :
    Integrable (d.scalarNormalizationTimeCompensator hT.le n t) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
  apply Integrable.mono' (integrable_const (d.amin⁻¹*d.amax*d.T))
    (d.scalarNormalizationTimeCompensator_measurable hT n t).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationTimeCompensator_bounds hT n t z).1]
    exact (d.scalarNormalizationTimeCompensator_bounds hT n t z).2)

/-- Pathwise convergence at every actual time, including partial cells. -/
theorem scalarNormalizationTimeCompensator_tendsto (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (L : ℝ≥0)
    (hL : ∀ᵐ r ∂volume,LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    Tendsto (fun n => d.scalarNormalizationTimeCompensator hT.le n t z) atTop (𝓝 t.1) := by
  simp_rw [d.scalarNormalizationTimeCompensator_integral hT]
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc 0 t.1),
      Tendsto (fun n => d.scalarNormalizationEnergyDensity hT.le n s z) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right t.2.2)
      (d.scalarNormalizationStepField_ae_tendsto hT L hL z)] with s hs
    have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
      (s,z (scalarTimeClamp d.T hT.le s))
    have hp := d.amin_pos.trans_le ha.1
    have he : (d.scalarNormalizationReal hT.le s z)^2*
        extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT.le s))=1 := by
      simp only [scalarNormalizationReal,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
    simpa only [scalarNormalizationEnergyDensity,he] using (hs.pow 2).mul_const
      (extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT.le s)))
  have hh := tendsto_integral_of_dominated_convergence
    (μ:=volume.restrict (Ioc 0 t.1)) (F:=fun n s => d.scalarNormalizationEnergyDensity hT.le n s z)
    (f:=fun _ => (1:ℝ)) (fun _ => d.amin⁻¹*d.amax)
    (fun n => (d.scalarNormalizationEnergyDensity_integrable hT.le n t z).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationEnergyDensity_bounds hT.le n s z).1]
      exact (d.scalarNormalizationEnergyDensity_bounds hT.le n s z).2)) hlim
  simpa [t.2.1] using hh

/-- Convergence in L1 at all times holds under any probability on paths. -/
theorem scalarNormalizationTimeCompensator_L1_tendsto (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (L : ℝ≥0)
    (hL : ∀ᵐ r ∂volume,LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) (t : Icc (0:ℝ) d.T) :
    Tendsto (fun n => ∫ z, |d.scalarNormalizationTimeCompensator hT.le n t z-t.1|
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence
    (μ:=(P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (F:=fun n z => |d.scalarNormalizationTimeCompensator hT.le n t z-t.1|)
    (f:=fun _ => (0:ℝ)) (fun _ => d.amin⁻¹*d.amax*d.T+d.T)
    (fun n => ((d.scalarNormalizationTimeCompensator_measurable hT n t).sub measurable_const).norm.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_abs]
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (d.scalarNormalizationTimeCompensator_bounds hT n t z).1,abs_of_nonneg t.2.1]
      exact add_le_add (d.scalarNormalizationTimeCompensator_bounds hT n t z).2 t.2.2))
    (ae_of_all _ (fun z => by
      simpa only [sub_self,abs_zero] using
        ((d.scalarNormalizationTimeCompensator_tendsto hT L hL t z).sub_const t.1).abs))
  simpa only [integral_zero] using hh

end OriginalLSVCoefficientValues
end
end LSV
