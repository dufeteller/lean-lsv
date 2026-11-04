import LSV.ScalarWeakSDE
import LSV.UniformGridItoLinear
import LSV.ScalarCoefficientStability

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem square_integral_le_mass_mul_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    (∫ ω,f ω ∂μ)^2≤μ.real univ*(∫ ω,(f ω)^2 ∂μ) := by
  have he := integral_abs_mul_le_sqrt μ f (fun _ => 1) hf (memLp_const 1)
  simp only [abs_one,mul_one,one_pow,integral_const,smul_eq_mul,mul_one] at he
  have hn := norm_integral_le_integral_norm (μ:=μ) f
  simp only [Real.norm_eq_abs] at hn
  have h := pow_le_pow_left₀ (abs_nonneg _) (hn.trans he) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (measureReal_nonneg : 0≤μ.real univ)] at h
  simpa only [mul_comm] using h

namespace OriginalLSVCoefficientValues

/-- The bounded variance along a continuous path, with the same harmless
extension in time as in the scalar construction. -/
def scalarVarianceAlongPath (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT s))

theorem scalarVarianceAlongPath_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarVarianceAlongPath hT p.1 p.2) :=
  (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
    (measurable_fst.prodMk (by fun_prop))

theorem scalarVarianceAlongPath_bounds (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.amin≤d.scalarVarianceAlongPath hT s z ∧ d.scalarVarianceAlongPath hT s z≤d.amax :=
  local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds _

theorem scalarVarianceAlongPath_abs_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : |d.scalarVarianceAlongPath hT s z|≤d.amax := by
  have h := d.scalarVarianceAlongPath_bounds hT s z
  rw [abs_of_nonneg (d.amin_pos.le.trans h.1)]
  exact h.2

theorem scalarPathBracket_eq_integral_extended (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarPathBracket hT t z=∫ s in Ioc 0 t.1,d.scalarVarianceAlongPath hT s z := by
  simp only [scalarPathBracket,scalarPathAction,mul_one,← mul_assoc,
    show (2:ℝ)*(1/2)=1 by norm_num,one_mul,scalarVarianceAlongPath]

theorem scalarPathBracket_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) : Measurable (d.scalarPathBracket hT t) := by
  have he : d.scalarPathBracket hT t=(fun z => ∫ s in Ioc 0 t.1,d.scalarVarianceAlongPath hT s z) :=
    funext (d.scalarPathBracket_eq_integral_extended hT t)
  rw [he]
  exact (d.scalarVarianceAlongPath_measurable hT).stronglyMeasurable.integral_prod_left'.measurable

theorem scalarVarianceAlongPath_integrable_time (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    IntegrableOn (fun s => d.scalarVarianceAlongPath hT s z) (Ioc 0 t) := by
  apply (integrable_const d.amax).mono'
    ((d.scalarVarianceAlongPath_measurable hT).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact ae_of_all _ (fun s => d.scalarVarianceAlongPath_abs_bound hT s z)

/-- The time Cauchy--Schwarz bound for the drift difference, including t=0. -/
theorem scalarPathBracket_difference_square_bound
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) (t : Icc (0:ℝ) d.T)
    (z w : C(Icc (0:ℝ) d.T,ℝ)) :
    (d.scalarPathBracket hT t z-d.scalarPathBracket hT t w)^2≤
      t.1*(∫ s in Ioc 0 t.1,(d.scalarVarianceAlongPath hT s z-d.scalarVarianceAlongPath hT s w)^2) := by
  rw [d.scalarPathBracket_eq_integral_extended,d.scalarPathBracket_eq_integral_extended,
    ← integral_sub (d.scalarVarianceAlongPath_integrable_time hT t.1 z)
      (d.scalarVarianceAlongPath_integrable_time hT t.1 w)]
  have hm : MemLp (fun s => d.scalarVarianceAlongPath hT s z-d.scalarVarianceAlongPath hT s w)
      2 (volume.restrict (Ioc 0 t.1)) := by
    apply (memLp_const (2*d.amax)).mono'
      (((d.scalarVarianceAlongPath_measurable hT).comp (measurable_id.prodMk measurable_const)).sub
        ((d.scalarVarianceAlongPath_measurable hT).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    exact ae_of_all _ (fun s => by
      change |d.scalarVarianceAlongPath hT s z-d.scalarVarianceAlongPath hT s w|≤2*d.amax
      have he := (abs_sub _ _).trans (add_le_add (d.scalarVarianceAlongPath_abs_bound hT s z)
        (d.scalarVarianceAlongPath_abs_bound hT s w))
      linarith)
  simpa only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal t.2.1] using square_integral_le_mass_mul_square _ _ hm

end OriginalLSVCoefficientValues
end
end LSV
