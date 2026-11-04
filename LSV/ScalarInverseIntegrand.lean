import LSV.ScalarNormalizationEnergyLimit
import LSV.ScalarInverseElementaryIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The diffusion coefficient in the original scalar SDE. -/
def scalarDiffusionIntegrand (d : OriginalLSVCoefficientValues)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  Real.sqrt (d.a (t.1,z t))

theorem scalarDiffusionIntegrand_progressive (d : OriginalLSVCoefficientValues) :
    IsStronglyProgressive (scalarNaturalPathFiltration d.T) d.scalarDiffusionIntegrand := by
  intro t
  have h := ((d.scalarNormalizationIntegrand_progressive t).measurable.inv).stronglyMeasurable
  change @StronglyMeasurable (Iic t × C(Icc (0:ℝ) d.T,ℝ)) ℝ _
    (Subtype.instMeasurableSpace.prod (scalarNaturalPathFiltration d.T t)) (fun p =>
    ((Real.sqrt (d.a (p.1.1.1,p.2 p.1.1)))⁻¹)⁻¹) at h
  simpa only [inv_inv,scalarDiffusionIntegrand] using h

/-- Extension for Lebesgue integration in time; it uses the original a on [0,T]. -/
def scalarDiffusionReal (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  Real.sqrt (extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT s)))

theorem scalarDiffusionReal_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarDiffusionReal hT p.1 p.2) := by
  apply Measurable.sqrt
  exact (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
    (measurable_fst.prodMk (by fun_prop))

theorem scalarDiffusionReal_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarDiffusionReal hT s z|≤Real.sqrt d.amax := by
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (s,z (scalarTimeClamp d.T hT s))
  exact (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (Real.sqrt_le_sqrt ha.2)

/-- Actual inverse coefficients on the same deterministic grids used to construct W. -/
def scalarDenormalizationStepField (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  d.scalarDenormalizationStep (d.scalarNormalizationGrid hT n) (d.scalarNormalizationCellIndex n s) z

theorem scalarDenormalizationStepField_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarDenormalizationStepField hT n p.1 p.2) :=
  (d.scalarNormalizationStepField_measurable hT n).inv

theorem scalarDenormalizationStepField_bound (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarDenormalizationStepField hT n s z|≤Real.sqrt d.amax :=
  d.scalarDenormalizationStep_bound _ _ z

theorem scalarDenormalizationStepField_ae_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      Tendsto (fun n => d.scalarDenormalizationStepField hT.le n s z) atTop
        (𝓝 (d.scalarDiffusionReal hT.le s z)) := by
  filter_upwards [d.scalarNormalizationStepField_ae_tendsto hT L hL z] with s hs
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (s,z (scalarTimeClamp d.T hT.le s))
  have hn : d.scalarNormalizationReal hT.le s z≠0 :=
    inv_ne_zero ((Real.sqrt_pos.mpr (d.amin_pos.trans_le ha.1)).ne')
  simpa only [scalarDenormalizationStepField,scalarDenormalizationStep,
    scalarNormalizationStepField,scalarNormalizationReal,inv_inv,scalarDiffusionReal] using hs.inv₀ hn

def scalarDiffusionEnergyError (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarDenormalizationStepField hT n s z-d.scalarDiffusionReal hT s z)^2

theorem scalarDiffusionEnergyError_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarDiffusionEnergyError hT n p.1 p.2) :=
  ((d.scalarDenormalizationStepField_measurable hT n).sub
    (d.scalarDiffusionReal_measurable hT)).pow_const 2

theorem scalarDiffusionEnergyError_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤d.scalarDiffusionEnergyError hT n s z ∧ d.scalarDiffusionEnergyError hT n s z≤4*d.amax := by
  have hd := (abs_sub (d.scalarDenormalizationStepField hT n s z)
    (d.scalarDiffusionReal hT s z)).trans
      (add_le_add (d.scalarDenormalizationStepField_bound hT n s z)
        (d.scalarDiffusionReal_bound hT s z))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  have ha := Real.sq_sqrt (d.amin_pos.le.trans d.amin_le_amax)
  exact ⟨sq_nonneg _,by dsimp [scalarDiffusionEnergyError]; nlinarith⟩

theorem scalarDiffusionEnergyError_integrable_time (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    IntegrableOn (fun s => d.scalarDiffusionEnergyError hT n s z) (Ioc 0 d.T) := by
  apply Integrable.mono' (integrable_const (4*d.amax))
    (((d.scalarDiffusionEnergyError_measurable hT n).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact ae_of_all _ (fun s => by
    change ‖d.scalarDiffusionEnergyError hT n s z‖≤4*d.amax
    rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarDiffusionEnergyError_bounds hT n s z).1]
    exact (d.scalarDiffusionEnergyError_bounds hT n s z).2)

theorem scalarDiffusionEnergyError_integral_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤(∫ s in Ioc 0 d.T,d.scalarDiffusionEnergyError hT n s z) ∧
    (∫ s in Ioc 0 d.T,d.scalarDiffusionEnergyError hT n s z)≤4*d.amax*d.T := by
  refine ⟨integral_nonneg (fun s => (d.scalarDiffusionEnergyError_bounds hT n s z).1),?_⟩
  have h := integral_mono_ae (d.scalarDiffusionEnergyError_integrable_time hT n z)
    (integrable_const (4*d.amax))
    (ae_of_all _ (fun s => (d.scalarDiffusionEnergyError_bounds hT n s z).2))
  simpa only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT,mul_comm] using h

/-- Convergence to the ORIGINAL diffusion coefficient in L2(dt dP), under
any probability law on continuous paths. Time continuity is not assumed. -/
theorem scalarDenormalizationStepField_energy_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    Tendsto (fun n => ∫ z, (∫ s in Ioc 0 d.T,d.scalarDiffusionEnergyError hT.le n s z)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  have ht (z : C(Icc (0:ℝ) d.T,ℝ)) :
      Tendsto (fun n => ∫ s in Ioc 0 d.T,d.scalarDiffusionEnergyError hT.le n s z) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ:=volume.restrict (Ioc 0 d.T)) (F:=fun n s => d.scalarDiffusionEnergyError hT.le n s z)
      (f:=fun _ => (0:ℝ)) (fun _ => 4*d.amax)
      (fun n => ((d.scalarDiffusionEnergyError_measurable hT.le n).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (fun s => by
        rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarDiffusionEnergyError_bounds hT.le n s z).1]
        exact (d.scalarDiffusionEnergyError_bounds hT.le n s z).2)) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [d.scalarDenormalizationStepField_ae_tendsto hT L hL z] with s hs
      simpa only [scalarDiffusionEnergyError,sub_self,zero_pow (by norm_num : (2:ℕ)≠0)] using
        ((hs.sub_const (d.scalarDiffusionReal hT.le s z)).pow 2)
  have hm (n : ℕ) : Measurable (fun z => ∫ s in Ioc 0 d.T,d.scalarDiffusionEnergyError hT.le n s z) :=
    (d.scalarDiffusionEnergyError_measurable hT.le n).stronglyMeasurable.integral_prod_left'.measurable
  have h := tendsto_integral_of_dominated_convergence
    (μ:=(P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (F:=fun n z => ∫ s in Ioc 0 d.T,d.scalarDiffusionEnergyError hT.le n s z)
    (f:=fun _ => (0:ℝ)) (fun _ => 4*d.amax*d.T)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarDiffusionEnergyError_integral_bounds hT.le n z).1]
      exact (d.scalarDiffusionEnergyError_integral_bounds hT.le n z).2)) (ae_of_all _ ht)
  simpa only [integral_zero] using h

end OriginalLSVCoefficientValues
end
end LSV
