import LSV.ScalarEulerQuadraticVariationLimit
import Mathlib.Probability.Process.Adapted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The future Brownian-normalization integrand; no stochastic integral is
presupposed in this definition. -/
def scalarNormalizationIntegrand (d : OriginalLSVCoefficientValues)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (Real.sqrt (d.a (t.1,z t)))⁻¹

/-- A Borel-in-time local variance composed with the continuous coordinate
process is progressively measurable for the natural coordinate filtration. -/
theorem scalarNormalizationIntegrand_progressive (d : OriginalLSVCoefficientValues) :
    IsStronglyProgressive (scalarNaturalPathFiltration d.T) d.scalarNormalizationIntegrand := by
  have hz : StronglyAdapted (scalarNaturalPathFiltration d.T)
      (fun t (z : C(Icc (0:ℝ) d.T,ℝ)) => z t) := by
    intro t
    apply scalarPathPast_stronglyMeasurable t _ (by fun_prop)
    intro z w hw
    exact hw t le_rfl
  have hp := hz.isStronglyProgressive_of_continuous (fun z => z.continuous)
  intro t
  have he : @Measurable (Iic t × C(Icc (0:ℝ) d.T,ℝ)) ℝ
      (Subtype.instMeasurableSpace.prod (scalarNaturalPathFiltration d.T t)) inferInstance
      (fun p => p.2 p.1.1) := (hp t).measurable
  have ht : @Measurable (Iic t × C(Icc (0:ℝ) d.T,ℝ)) ℝ
      (Subtype.instMeasurableSpace.prod (scalarNaturalPathFiltration d.T t)) inferInstance
      (fun p => p.1.1.1) := measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
  exact (((d.a_measurable.comp (ht.prodMk he)).sqrt).inv).stronglyMeasurable

theorem scalarNormalizationIntegrand_bound (d : OriginalLSVCoefficientValues)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarNormalizationIntegrand t z| ≤ (Real.sqrt d.amin)⁻¹ := by
  have ha := d.a_bounds t t.property (z t)
  rw [scalarNormalizationIntegrand,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr d.amin_pos) (Real.sqrt_le_sqrt ha.1)

theorem scalarNormalizationIntegrand_energy (d : OriginalLSVCoefficientValues)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    (d.scalarNormalizationIntegrand t z)^2*d.a (t.1,z t)=1 := by
  have ha : 0<d.a (t.1,z t) := d.amin_pos.trans_le (d.a_bounds t t.property (z t)).1
  simp only [scalarNormalizationIntegrand,inv_pow,Real.sq_sqrt ha.le]
  exact inv_mul_cancel₀ ha.ne'

/-- Extension used only to integrate in real time. Inside [0,T] it agrees
with the integrand above; outside the interval the original a is not used. -/
def scalarNormalizationReal (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (Real.sqrt (extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT s))))⁻¹

theorem scalarNormalizationReal_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarNormalizationReal hT p.1 p.2) := by
  apply Measurable.inv
  apply Measurable.sqrt
  exact (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
    (measurable_fst.prodMk (by fun_prop))

theorem scalarNormalizationReal_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarNormalizationReal hT s z|≤(Real.sqrt d.amin)⁻¹ := by
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (s,z (scalarTimeClamp d.T hT s))
  rw [scalarNormalizationReal,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr d.amin_pos) (Real.sqrt_le_sqrt ha.1)

/-- The normalization is genuinely square integrable on the occupation
space for every probability law, without an initial moment assumption. -/
theorem scalarNormalizationReal_memLp_two (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    MemLp (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarNormalizationReal hT p.1 p.2) 2
      ((volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ))) := by
  apply (memLp_const ((Real.sqrt d.amin)⁻¹)).mono'
    (d.scalarNormalizationReal_measurable hT).aestronglyMeasurable
  exact ae_of_all _ (fun p => d.scalarNormalizationReal_bound hT p.1 p.2)

/-- Exact energy of the normalization, prior to constructing its integral.
This will become the Brownian bracket only after the stochastic-integral
extension and its compensator theorem have actually been proved. -/
theorem scalarNormalizationReal_energy_integral (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : ℝ) (ht : 0≤t) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    (∫ s in Ioc 0 t, (d.scalarNormalizationReal hT s z)^2*
      extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT s)))=t := by
  have he (s : ℝ) : (d.scalarNormalizationReal hT s z)^2*
      extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT s))=1 := by
    have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
      (s,z (scalarTimeClamp d.T hT s))
    have hp := d.amin_pos.trans_le ha.1
    simp only [scalarNormalizationReal,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  simp_rw [he]
  simp [ht]

end OriginalLSVCoefficientValues
end
end LSV
