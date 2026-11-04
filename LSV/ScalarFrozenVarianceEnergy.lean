import LSV.ScalarSDEPathFields
import LSV.UniformStepTimeIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Frozen variance on the predictable grid of the scalar construction. -/
def scalarFrozenVariance (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n k : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT n) k z)^2

theorem scalarFrozenVariance_eq_average (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n k : ℕ) (hk : k<n+1) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarFrozenVariance hT.le n k z=
      d.scalarEulerVariance (d.scalarNormalizationGrid hT.le n k).1 (d.scalarEulerMesh n)
        (z (d.scalarNormalizationGrid hT.le n k)) := by
  simp only [scalarFrozenVariance,scalarDenormalizationStep,scalarNormalizationStep,
    d.scalarNormalizationGrid_cell hT n k hk,if_pos (d.scalarEulerMesh_pos hT n),inv_inv]
  exact Real.sq_sqrt (d.amin_pos.le.trans
    (d.scalarEulerVariance_bounds _ _ (d.scalarEulerMesh_pos hT n) _).1)

theorem scalarFrozenVariance_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n k : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarFrozenVariance hT n k z|≤d.amax := by
  have hb := pow_le_pow_left₀ (abs_nonneg _)
    (d.scalarDenormalizationStep_bound (d.scalarNormalizationGrid hT n) k z) 2
  simpa only [scalarFrozenVariance,sq_abs,abs_sq,
    Real.sq_sqrt (d.amin_pos.le.trans d.amin_le_amax)] using hb

theorem scalarFrozenVariance_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n k : ℕ) : Measurable (d.scalarFrozenVariance hT n k) :=
  (((d.scalarDenormalizationStep_adapted _ k).mono
    ((scalarNaturalPathFiltration d.T).le _)).measurable).pow_const 2

def scalarFrozenVarianceError (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.uniformStepField n (d.scalarFrozenVariance hT n) s z-d.scalarVarianceAlongPath hT s z)^2

theorem scalarFrozenVarianceError_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) : Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) =>
      d.scalarFrozenVarianceError hT n p.1 p.2) :=
  ((d.uniformStepField_measurable n _ (d.scalarFrozenVariance_measurable hT n)).sub
    (d.scalarVarianceAlongPath_measurable hT)).pow_const 2

/-- Squaring the bounded diffusion coefficients transfers their L2 error
into an L2 error for the frozen drift coefficients. -/
theorem scalarFrozenVarianceError_le_diffusion (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarFrozenVarianceError hT n s z≤4*d.amax*d.scalarDiffusionEnergyError hT n s z := by
  let u := d.scalarDenormalizationStepField hT n s z
  let v := d.scalarDiffusionReal hT s z
  have hu : |u|≤Real.sqrt d.amax := d.scalarDenormalizationStepField_bound hT n s z
  have hv : |v|≤Real.sqrt d.amax := d.scalarDiffusionReal_bound hT s z
  have he : v^2=d.scalarVarianceAlongPath hT s z :=
    Real.sq_sqrt (d.amin_pos.le.trans (d.scalarVarianceAlongPath_bounds hT s z).1)
  have hab := (abs_add_le u v).trans (add_le_add hu hv)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at hsq
  have haa := Real.sq_sqrt (d.amin_pos.le.trans d.amin_le_amax)
  have hsum : (u+v)^2≤4*d.amax := by nlinarith
  change (u^2-d.scalarVarianceAlongPath hT s z)^2≤4*d.amax*(u-v)^2
  rw [← he]
  calc
    (u^2-v^2)^2=(u+v)^2*(u-v)^2 := by ring
    _≤4*d.amax*(u-v)^2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

theorem scalarFrozenVarianceError_integrable_time (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    IntegrableOn (fun s => d.scalarFrozenVarianceError hT n s z) (Ioc 0 t) := by
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  apply (integrable_const (16*d.amax^2)).mono'
    (((d.scalarFrozenVarianceError_measurable hT n).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  apply ae_of_all
  intro s
  change ‖d.scalarFrozenVarianceError hT n s z‖≤16*d.amax^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have he := d.scalarFrozenVarianceError_le_diffusion hT n s z
  have hd := (mul_le_mul_of_nonneg_left (d.scalarDiffusionEnergyError_bounds hT n s z).2
    (by positivity : 0≤4*d.amax))
  nlinarith

theorem scalarFrozenVarianceEnergy_le (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    (∫ s in Ioc 0 d.T,d.scalarFrozenVarianceError hT n s z)≤
      4*d.amax*(∫ s in Ioc 0 d.T,d.scalarDiffusionEnergyError hT n s z) := by
  rw [← integral_const_mul]
  exact integral_mono (d.scalarFrozenVarianceError_integrable_time hT n d.T z)
    ((d.scalarDiffusionEnergyError_integrable_time hT n z).const_mul _) (fun s =>
      d.scalarFrozenVarianceError_le_diffusion hT n s z)

theorem scalarFrozenVarianceEnergy_memLp (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    MemLp (fun z => ∫ s in Ioc 0 d.T,d.scalarFrozenVarianceError hT n s z) 2 (P:Measure _) := by
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  apply (memLp_const (16*d.amax^2*d.T)).mono'
    ((d.scalarFrozenVarianceError_measurable hT n).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have hv := d.scalarFrozenVarianceEnergy_le hT n z
  have hd := mul_le_mul_of_nonneg_left (d.scalarDiffusionEnergyError_integral_bounds hT n z).2
    (by positivity : 0≤4*d.amax)
  nlinarith

/-- No moment of the initial position, or time regularity of a, enters
this convergence. It holds under every law on continuous paths. -/
theorem scalarFrozenVarianceEnergy_tendsto (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) :
    Tendsto (fun n => ∫ z,(∫ s in Ioc 0 d.T,d.scalarFrozenVarianceError hT.le n s z)
      ∂(P:Measure _)) atTop (𝓝 0) := by
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hd := (d.scalarDenormalizationStepField_energy_tendsto hT L hL P).const_mul (4*d.amax)
  simp only [mul_zero] at hd
  apply squeeze_zero (fun n => integral_nonneg (fun z => integral_nonneg (fun s => sq_nonneg _))) _ hd
  intro n
  rw [← integral_const_mul]
  apply integral_mono ((d.scalarFrozenVarianceEnergy_memLp hT.le n P).integrable (by norm_num))
  · apply (integrable_const (16*d.amax^2*d.T)).mono'
      (((d.scalarDiffusionEnergyError_measurable hT.le n).stronglyMeasurable.integral_prod_left').const_mul _).aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity)
      (d.scalarDiffusionEnergyError_integral_bounds hT.le n z).1)]
    have hh := mul_le_mul_of_nonneg_left (d.scalarDiffusionEnergyError_integral_bounds hT.le n z).2
      (by positivity : 0≤4*d.amax)
    nlinarith
  · exact fun z => d.scalarFrozenVarianceEnergy_le hT.le n z

end OriginalLSVCoefficientValues
end
end LSV
