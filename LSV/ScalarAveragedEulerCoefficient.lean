import LSV.OriginalScalarLipschitz
import LSV.OriginalPeriodicCoefficientAssembly

open MeasureTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Averaging in time, rather than sampling at grid points, is essential
when the original local variance is only Borel in time. -/
def scalarTimeAverage (a : ℝ × ℝ → ℝ) (t h x : ℝ) : ℝ :=
  h⁻¹ * ∫ s in Ioc t (t+h), a (s,x)

theorem scalarTimeAverage_mul (a : ℝ × ℝ → ℝ) (t h x : ℝ) (hh : h≠0) :
    h*scalarTimeAverage a t h x=∫ s in Ioc t (t+h),a (s,x) := by
  simp [scalarTimeAverage,← mul_assoc,hh]

theorem scalarTimeAverage_measurable (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (t h : ℝ) : Measurable (scalarTimeAverage a t h) := by
  exact measurable_const.mul (ha.stronglyMeasurable.integral_prod_left'.measurable)

theorem scalarTimeAverage_bounds (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (amin amax t h : ℝ) (hh : 0<h) (hmin : 0≤amin)
    (hb : ∀ z, amin≤a z ∧ a z≤amax) :
    ∀ x, amin≤scalarTimeAverage a t h x ∧ scalarTimeAverage a t h x≤amax := by
  intro x
  have hmax : 0≤amax := hmin.trans ((hb (t,x)).1.trans (hb (t,x)).2)
  have hi : IntegrableOn (fun s=>a (s,x)) (Ioc t (t+h)) := by
    apply Integrable.mono' (integrable_const amax)
      ((ha.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    exact ae_of_all _ (fun s=>by
      change ‖a (s,x)‖≤amax
      rw [Real.norm_eq_abs,abs_of_nonneg (hmin.trans (hb (s,x)).1)]
      exact (hb (s,x)).2)
  have hlo := integral_mono_ae (integrable_const amin) hi
    (ae_of_all _ (fun s=>(hb (s,x)).1))
  have hup := integral_mono_ae hi (integrable_const amax)
    (ae_of_all _ (fun s=>(hb (s,x)).2))
  simp only [integral_const,smul_eq_mul] at hlo hup
  simp [Real.volume_real_Ioc,max_eq_left hh.le] at hlo hup
  dsimp [scalarTimeAverage]
  constructor
  · have hh' := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hh.le)
    simpa [← mul_assoc,inv_mul_cancel₀ hh.ne'] using hh'
  · have hh' := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hh.le)
    simpa [← mul_assoc,inv_mul_cancel₀ hh.ne'] using hh'

/-- A common null set of times is harmless for the time-averaged step. -/
theorem scalarTimeAverage_congr (a b : ℝ × ℝ → ℝ) (t h : ℝ)
    (hab : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)), ∀ x,a (s,x)=b (s,x)) :
    scalarTimeAverage a t h=scalarTimeAverage b t h := by
  funext x
  unfold scalarTimeAverage
  congr 1
  exact integral_congr_ae (hab.mono (fun s hs=>hs x))

theorem scalarTimeAverage_lipschitz (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (A t h : ℝ) (hh : 0<h) (hA : 0≤A) (hb : ∀ z,|a z|≤A)
    (K : ℝ≥0)
    (hLip : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)),LipschitzWith K (fun x=>a (s,x))) :
    LipschitzWith K (scalarTimeAverage a t h) := by
  have hi (x : ℝ) : Integrable (fun s=>a (s,x)) (volume.restrict (Ioc t (t+h))) := by
    apply Integrable.mono' (integrable_const A)
      ((ha.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    exact ae_of_all _ (fun s=>by simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs] using hb (s,x))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  have hdiff : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)),
      ‖a (s,x)-a (s,y)‖≤(K:ℝ)*|x-y| := by
    filter_upwards [hLip] with s hs
    simpa only [Real.dist_eq,Real.norm_eq_abs] using hs.dist_le_mul x y
  have hn := norm_integral_le_of_norm_le_const hdiff
  simp only [Measure.real,Measure.restrict_apply_univ] at hn
  simp only [Real.volume_Ioc,add_sub_cancel_left,ENNReal.toReal_ofReal hh.le,
    Real.norm_eq_abs] at hn
  dsimp [scalarTimeAverage]
  rw [← mul_sub,← integral_sub (hi x) (hi y),abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hh.le)]
  calc h⁻¹ * |∫ s in Ioc t (t+h),a (s,x)-a (s,y)|
      ≤ h⁻¹*((K:ℝ)*|x-y| * h) := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hh.le)
    _ = (K:ℝ)*|x-y| := by field_simp

namespace OriginalLSVCoefficientValues

/-- The original bounded coefficient is extended by a_min outside [0,T].
There is no new derivative or time-continuity hypothesis in this definition. -/
def scalarEulerVariance (d : OriginalLSVCoefficientValues) (t h : ℝ) : ℝ → ℝ :=
  scalarTimeAverage (extendedFactorDiffusion d.T d.amin d.a) t h

theorem scalarEulerVariance_measurable (d : OriginalLSVCoefficientValues) (t h : ℝ) :
    Measurable (d.scalarEulerVariance t h) :=
  scalarTimeAverage_measurable _
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable) t h

theorem scalarEulerVariance_bounds (d : OriginalLSVCoefficientValues) (t h : ℝ)
    (hh : 0<h) (x : ℝ) :
    d.amin≤d.scalarEulerVariance t h x ∧ d.scalarEulerVariance t h x≤d.amax :=
  scalarTimeAverage_bounds _
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    d.amin d.amax t h hh d.amin_pos.le
    (local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds) x

/-- The Lipschitz constant of every time-averaged spatial coefficient is
derived from the original weak derivatives, and is independent of the cell. -/
theorem scalarEulerVariance_uniform_lipschitz (d : OriginalLSVCoefficientValues)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ C : ℝ≥0,∀ t h,0<h → LipschitzWith C (d.scalarEulerVariance t h) := by
  obtain ⟨C,-,hL⟩ := original_scalar_spatial_lipschitz d.T d.amin d.amax K d.amin_pos
    d.amin_le_amax hK d.a D DD d.a_measurable hD hDD d.a_bounds hb hsec hc
  have hLe : ∀ᵐ t ∂volume,LipschitzWith C
      (fun x=>extendedFactorDiffusion d.T d.amin d.a (t,x)) := by
    have h := (ae_restrict_iff' measurableSet_Icc).mp hL
    filter_upwards [h] with t ht
    by_cases htime : t∈Icc 0 d.T
    · simpa only [extendedFactorDiffusion,ite_eq_left htime] using (ht htime).1
    · simpa only [extendedFactorDiffusion,ite_eq_right htime] using
        (LipschitzWith.const d.amin).weaken (show 0≤C from bot_le)
  refine ⟨C,fun t h hh=>?_⟩
  apply scalarTimeAverage_lipschitz _
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    d.amax t h hh (d.amin_pos.le.trans d.amin_le_amax)
  · intro z
    have he := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds z
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  · exact hLe.filter_mono (ae_restrict_le (s:=Ioc t (t+h)))

end OriginalLSVCoefficientValues
end
end LSV
