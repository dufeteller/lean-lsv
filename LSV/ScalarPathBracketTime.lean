import LSV.ScalarPathCompensated
import LSV.ScalarOriginalBracketConsistency

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarTimeClamp_value (T : ℝ) (hT : 0≤T) (s : ℝ) (hs : s∈Icc 0 T) :
    (scalarTimeClamp T hT s).1=s := by
  change max 0 (min T s)=s
  rw [min_eq_right hs.2,max_eq_right hs.1]

theorem bounded_primitive_time_bound (f : ℝ → ℝ) (hf : Measurable f)
    (A : ℝ) (hb : ∀ u,|f u|≤A) (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    |(∫ u in Ioc 0 t,f u)-(∫ u in Ioc 0 s,f u)|≤A*|t-s| := by
  have hi (v : ℝ) (hv : 0≤v) : IntervalIntegrable f volume 0 v := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr
    apply Integrable.mono' (integrable_const A) hf.aestronglyMeasurable
    exact ae_of_all _ (fun u=>hb u)
  rw [← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_interval_sub_left (hi t ht) (hi s hs),← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun u _=>hb u)

namespace OriginalLSVCoefficientValues

theorem scalarPathBracket_time_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (s t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarPathBracket hT t z-d.scalarPathBracket hT s z|≤d.amax*|t.1-s.1| := by
  have hb (u : ℝ) : |extendedFactorDiffusion d.T d.amin d.a
      (u,z (scalarTimeClamp d.T hT u))|≤d.amax := by
    have he := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds (u,z (scalarTimeClamp d.T hT u))
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  have hm : Measurable (fun u=>extendedFactorDiffusion d.T d.amin d.a
      (u,z (scalarTimeClamp d.T hT u))) :=
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
      (measurable_id.prodMk (by fun_prop))
  have he := bounded_primitive_time_bound _ hm d.amax hb s t s.2.1 t.2.1
  simpa only [scalarPathBracket,scalarPathAction,mul_one,← mul_assoc,
    show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using he

theorem scalarPathBracket_continuous_time (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : Continuous (fun t=>d.scalarPathBracket hT t z) := by
  apply LipschitzWith.continuous (K:=⟨d.amax,d.amin_pos.le.trans d.amin_le_amax⟩)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  change |d.scalarPathBracket hT t z-d.scalarPathBracket hT s z|≤d.amax*|t.1-s.1|
  exact d.scalarPathBracket_time_bound hT s t z

theorem scalarPathBracket_polygonal (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (N : ℕ) (h : ℝ) (t : Icc (0:ℝ) d.T) (z : ℕ → ℝ) :
    d.scalarPathBracket hT t (scalarPolygonalPath d.T N h z)=d.scalarEulerOriginalBracket N h t z := by
  simp only [scalarPathBracket,scalarPathAction,mul_one,← mul_assoc,
    show (2:ℝ)*(1/2)=1 by norm_num,one_mul,scalarEulerOriginalBracket]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsT : s∈Icc 0 d.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
  change extendedFactorDiffusion d.T d.amin d.a
    (s,scalarPolygonal N h z (scalarTimeClamp d.T hT s).1)=_
  rw [scalarTimeClamp_value d.T hT s hsT]

theorem scalarPathCompensated_continuous_time (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : Continuous (fun t=>d.scalarPathCompensated hT t z) :=
  (z.continuous.sub continuous_const).add ((d.scalarPathBracket_continuous_time hT z).div_const 2)

theorem scalarPathSquareCompensated_continuous_time (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : Continuous (fun t=>d.scalarPathSquareCompensated hT t z) :=
  ((d.scalarPathCompensated_continuous_time hT z).pow 2).sub (d.scalarPathBracket_continuous_time hT z)

end OriginalLSVCoefficientValues
end
end LSV
