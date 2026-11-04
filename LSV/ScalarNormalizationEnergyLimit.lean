import LSV.ScalarNormalizationGrid

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def scalarNormalizationEnergyError (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarNormalizationStepField hT n t z-d.scalarNormalizationReal hT t z)^2*
    extendedFactorDiffusion d.T d.amin d.a (t,z (scalarTimeClamp d.T hT t))

theorem scalarNormalizationEnergyError_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarNormalizationEnergyError hT n p.1 p.2) := by
  apply (((d.scalarNormalizationStepField_measurable hT n).sub
    (d.scalarNormalizationReal_measurable hT)).pow_const 2).mul
  exact (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
    (measurable_fst.prodMk (by fun_prop))

theorem scalarNormalizationEnergyError_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤d.scalarNormalizationEnergyError hT n t z ∧
    d.scalarNormalizationEnergyError hT n t z≤4*d.amin⁻¹*d.amax := by
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (t,z (scalarTimeClamp d.T hT t))
  have hdiff := (abs_sub (d.scalarNormalizationStepField hT n t z)
    (d.scalarNormalizationReal hT t z)).trans
      (add_le_add (d.scalarNormalizationStepField_bound hT n t z)
        (d.scalarNormalizationReal_bound hT t z))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hnorm : ((Real.sqrt d.amin)⁻¹+(Real.sqrt d.amin)⁻¹)^2=4*d.amin⁻¹ := by
    calc _ = 4*((Real.sqrt d.amin)⁻¹)^2 := by ring
      _ = _ := by rw [inv_pow,Real.sq_sqrt d.amin_pos.le]
  rw [sq_abs,hnorm] at hs
  exact ⟨mul_nonneg (sq_nonneg _) (d.amin_pos.le.trans ha.1),
    mul_le_mul hs ha.2 (d.amin_pos.le.trans ha.1)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr d.amin_pos.le))⟩

theorem scalarNormalizationEnergyError_integrable_time (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    IntegrableOn (fun t => d.scalarNormalizationEnergyError hT n t z) (Ioc 0 d.T) := by
  apply Integrable.mono' (integrable_const (4*d.amin⁻¹*d.amax))
    (((d.scalarNormalizationEnergyError_measurable hT n).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all _ (fun t => by
    change ‖d.scalarNormalizationEnergyError hT n t z‖≤4*d.amin⁻¹*d.amax
    rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationEnergyError_bounds hT n t z).1]
    exact (d.scalarNormalizationEnergyError_bounds hT n t z).2)

theorem scalarNormalizationEnergyError_integral_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤(∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT n t z) ∧
    (∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT n t z)≤4*d.amin⁻¹*d.amax*d.T := by
  refine ⟨integral_nonneg (fun t => (d.scalarNormalizationEnergyError_bounds hT n t z).1),?_⟩
  have h := integral_mono_ae (d.scalarNormalizationEnergyError_integrable_time hT n z)
    (integrable_const (4*d.amin⁻¹*d.amax))
    (ae_of_all _ (fun t => (d.scalarNormalizationEnergyError_bounds hT n t z).2))
  simpa only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT,mul_comm] using h

/-- The actual time-averaged normalization converges in bracket energy,
under any probability on continuous paths. No moment of Z_0 is needed. -/
theorem scalarNormalizationStepField_energy_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    Tendsto (fun n => ∫ z, (∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT.le n t z)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  have ht (z : C(Icc (0:ℝ) d.T,ℝ)) :
      Tendsto (fun n => ∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT.le n t z) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ:=volume.restrict (Ioc 0 d.T)) (F:=fun n t => d.scalarNormalizationEnergyError hT.le n t z)
      (f:=fun _ => (0:ℝ)) (fun _ => 4*d.amin⁻¹*d.amax)
      (fun n => ((d.scalarNormalizationEnergyError_measurable hT.le n).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationEnergyError_bounds hT.le n t z).1]
        exact (d.scalarNormalizationEnergyError_bounds hT.le n t z).2)) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [d.scalarNormalizationStepField_ae_tendsto hT L hL z] with t ht
      simpa only [scalarNormalizationEnergyError,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul]
        using ((ht.sub_const (d.scalarNormalizationReal hT.le t z)).pow 2).mul_const
          (extendedFactorDiffusion d.T d.amin d.a (t,z (scalarTimeClamp d.T hT.le t)))
  have hm (n : ℕ) : Measurable (fun z => ∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT.le n t z) :=
    (d.scalarNormalizationEnergyError_measurable hT.le n).stronglyMeasurable.integral_prod_left'.measurable
  have h := tendsto_integral_of_dominated_convergence
    (μ:=(P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (F:=fun n z => ∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT.le n t z)
    (f:=fun _ => (0:ℝ)) (fun _ => 4*d.amin⁻¹*d.amax*d.T)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarNormalizationEnergyError_integral_bounds hT.le n z).1]
      exact (d.scalarNormalizationEnergyError_integral_bounds hT.le n z).2))
    (ae_of_all _ ht)
  simpa only [integral_zero] using h

theorem original_scalar_normalization_energy_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    Tendsto (fun n => ∫ z, (∫ t in Ioc 0 d.T,d.scalarNormalizationEnergyError hT.le n t z)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  exact d.scalarNormalizationStepField_energy_tendsto hT L hL P

end OriginalLSVCoefficientValues
end
end LSV
