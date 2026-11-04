import LSV.ScalarFrozenVarianceEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The integrated frozen variance, using the same time grid as the
stochastic approximation. -/
def scalarFrozenBracket (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  ∫ s in Ioc 0 t.1,d.uniformStepField n (d.scalarFrozenVariance hT n) s z

theorem scalarFrozenBracket_eq_clock (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarFrozenBracket hT.le n t z=
      elementaryMartingaleProcess (fun u (_ : C(Icc (0:ℝ) d.T,ℝ)) => u.1)
        (d.scalarNormalizationGrid hT.le n) (d.scalarFrozenVariance hT.le n) (n+1) t z :=
  (d.uniformStepProcess_clock_identity hT n _ d.amax (d.amin_pos.le.trans d.amin_le_amax)
    (d.scalarFrozenVariance_bound hT.le n) z t).symm

theorem scalarFrozenVarianceField_memLp_time (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    MemLp (fun s => d.uniformStepField n (d.scalarFrozenVariance hT n) s z)
      2 (volume.restrict (Ioc 0 t)) := by
  apply (memLp_const d.amax).mono'
    (((d.uniformStepField_measurable n _ (d.scalarFrozenVariance_measurable hT n)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all _ (fun s => d.scalarFrozenVariance_bound hT n _ z)

theorem scalarFrozenBracket_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) : Measurable (d.scalarFrozenBracket hT n t) :=
  (d.uniformStepField_measurable n _ (d.scalarFrozenVariance_measurable hT n)).stronglyMeasurable.integral_prod_left'.measurable

theorem scalarFrozenBracket_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarFrozenBracket hT n t z|≤d.T*d.amax := by
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hn := norm_integral_le_integral_norm (μ:=volume.restrict (Ioc 0 t.1))
    (fun s => d.uniformStepField n (d.scalarFrozenVariance hT n) s z)
  have hb := integral_mono_ae ((d.scalarFrozenVarianceField_memLp_time hT n t.1 z).integrable (by norm_num)).norm
    (integrable_const d.amax) (ae_of_all _ (fun s => d.scalarFrozenVariance_bound hT n _ z))
  have hc : (∫ s in Ioc 0 t.1,d.amax)=t.1*d.amax := by
    simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal t.2.1]
  rw [hc] at hb
  exact (hn.trans hb).trans (mul_le_mul_of_nonneg_right t.2.2 ha)

theorem scalarFrozenBracket_memLp (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    MemLp (d.scalarFrozenBracket hT n t) 2 (P:Measure _) :=
  (memLp_const (d.T*d.amax)).mono' (d.scalarFrozenBracket_measurable hT n t).aestronglyMeasurable
    (ae_of_all _ (d.scalarFrozenBracket_bound hT n t))

/-- A pathwise bound uniform over t. The energy is computed on [0,T],
so no supremum or regularity in t is hidden in a limiting assumption. -/
theorem scalarFrozenBracket_error_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    (d.scalarFrozenBracket hT n t z-d.scalarPathBracket hT t z)^2≤
      d.T*(∫ s in Ioc 0 d.T,d.scalarFrozenVarianceError hT n s z) := by
  have ha : MemLp (fun s => d.scalarVarianceAlongPath hT s z) 2 (volume.restrict (Ioc 0 t.1)) :=
    (memLp_const d.amax).mono'
      (((d.scalarVarianceAlongPath_measurable hT).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ (fun s => d.scalarVarianceAlongPath_abs_bound hT s z))
  have hf := d.scalarFrozenVarianceField_memLp_time hT n t.1 z
  rw [scalarFrozenBracket,d.scalarPathBracket_eq_integral_extended,
    ← integral_sub (hf.integrable (by norm_num)) (ha.integrable (by norm_num))]
  have he := square_integral_le_mass_mul_square (volume.restrict (Ioc 0 t.1)) _ (hf.sub ha)
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal t.2.1] at he
  have hi : (∫ s in Ioc 0 t.1,d.scalarFrozenVarianceError hT n s z)≤
      ∫ s in Ioc 0 d.T,d.scalarFrozenVarianceError hT n s z :=
    setIntegral_mono_set (d.scalarFrozenVarianceError_integrable_time hT n d.T z)
      (ae_of_all _ (fun s => sq_nonneg _))
      (ae_of_all _ (fun s hs => ⟨hs.1,hs.2.trans t.2.2⟩))
  change _≤t.1*(∫ s in Ioc 0 t.1,d.scalarFrozenVarianceError hT n s z) at he
  exact he.trans (mul_le_mul t.2.2 hi
    (integral_nonneg (fun s => sq_nonneg _)) hT)

/-- Mean-square drift consistency, with one bound valid at all times. -/
theorem scalarFrozenBracket_integral_error_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) (n : ℕ) (t : Icc (0:ℝ) d.T) :
    (∫ z,(d.scalarFrozenBracket hT n t z-d.scalarPathBracket hT t z)^2 ∂(P:Measure _))≤
      d.T*(∫ z,(∫ s in Ioc 0 d.T,d.scalarFrozenVarianceError hT n s z) ∂(P:Measure _)) := by
  have hA : MemLp (d.scalarPathBracket hT t) 2 (P:Measure _) :=
    (memLp_const (d.T*d.amax)).mono' (d.scalarPathBracket_measurable hT t).aestronglyMeasurable
      (ae_of_all _ (d.scalarPathBracket_bound hT t))
  rw [← integral_const_mul]
  exact integral_mono ((d.scalarFrozenBracket_memLp hT n t P).sub hA).integrable_sq
    (((d.scalarFrozenVarianceEnergy_memLp hT n P).integrable (by norm_num)).const_mul _)
    (d.scalarFrozenBracket_error_bound hT n t)

end OriginalLSVCoefficientValues
end
end LSV
