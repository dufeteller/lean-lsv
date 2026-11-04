import LSV.IntervalAverageDifferentiation
import LSV.ScalarNormalizationCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Freezing the spatial argument inside a time average costs only the
spatial Lipschitz constant times the oscillation of the path on the cell. -/
theorem frozen_time_average_error (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (B : ℝ) (hb : ∀ p, |a p|≤B) (L : ℝ≥0)
    (hL : ∀ᵐ r ∂volume,LipschitzWith L (fun x => a (r,x)))
    (z : ℝ → ℝ) (hz : Measurable z) (s t : ℝ) (hst : s<t)
    (δ : ℝ) (hosc : ∀ r∈Ioc s t,|z r-z s|≤δ) :
    |scalarTimeAverage a s (t-s) (z s)-
      (t-s)⁻¹*(∫ r in Ioc s t,a (r,z r))|≤(L:ℝ)*δ := by
  have hi (w : ℝ → ℝ) (hw : Measurable w) : IntegrableOn (fun r => a (r,w r)) (Ioc s t) := by
    apply Integrable.mono' (integrable_const B) ((ha.comp (measurable_id.prodMk hw)).aestronglyMeasurable)
    exact ae_of_all _ (fun r => hb (r,w r))
  have hn : ∀ᵐ r ∂volume.restrict (Ioc s t),‖a (r,z s)-a (r,z r)‖≤(L:ℝ)*δ := by
    filter_upwards [ae_restrict_of_ae hL,ae_restrict_mem measurableSet_Ioc] with r hr hrs
    have h := hr.dist_le_mul (z s) (z r)
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hosc r hrs) L.coe_nonneg)
  have he := norm_integral_le_of_norm_le_const hn
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_pos.mpr hst).le,Real.norm_eq_abs] at he
  simp only [scalarTimeAverage,add_sub_cancel,← mul_sub,
    ← integral_sub (hi _ measurable_const) (hi _ hz),abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hst).le)]
  calc (t-s)⁻¹*|_| ≤(t-s)⁻¹*((L:ℝ)*δ*(t-s)) :=
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (sub_pos.mpr hst).le)
    _ = _ := by field_simp [(sub_pos.mpr hst).ne']

namespace OriginalLSVCoefficientValues

/-- For each fixed continuous path, frozen time averages converge at a.e.
time along every family of shrinking cells containing that time. -/
theorem scalarPath_frozen_average_ae_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    ∀ᵐ x ∂volume, ∀ s t : ℕ → Icc (0:ℝ) d.T,
      (∀ n,s n<t n) → (∀ n,(s n).1≤x) → (∀ n,x≤(t n).1) →
      Tendsto (fun n => (t n).1-(s n).1) atTop (𝓝 0) →
      Tendsto (fun n => d.scalarEulerVariance (s n).1 ((t n).1-(s n).1) (z (s n)))
        atTop (𝓝 (extendedFactorDiffusion d.T d.amin d.a (x,z (scalarTimeClamp d.T hT x)))) := by
  let a := extendedFactorDiffusion d.T d.amin d.a
  let zp := fun r => z (scalarTimeClamp d.T hT r)
  let f := fun r => a (r,zp r)
  have ha : Measurable a := extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable
  have hzp : Measurable zp := by fun_prop
  have hf : Measurable f := ha.comp (measurable_id.prodMk hzp)
  have hb (p : ℝ × ℝ) : |a p|≤d.amax := by
    have h := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds p
    rw [abs_of_nonneg (d.amin_pos.le.trans h.1)]
    exact h.2
  have hloc : LocallyIntegrable f volume :=
    (locallyIntegrable_const d.amax).mono hf.aestronglyMeasurable
      (ae_of_all _ (fun r => (hb (r,zp r)).trans (le_abs_self _)))
  filter_upwards [ae_tendsto_interval_average f hloc] with x hx
  intro s t hst hsx hxt hsize
  have heval (r : Icc (0:ℝ) d.T) : zp r=z r := by
    dsimp [zp]
    congr 1
    exact Subtype.ext (scalarTimeClamp_value d.T hT r r.property)
  have herror : Tendsto (fun n => d.scalarEulerVariance (s n).1 ((t n).1-(s n).1) (z (s n))-
      ((t n).1-(s n).1)⁻¹*(∫ r in Ioc (s n).1 (t n).1,f r)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε/((L:ℝ)+1)
    have hδ : 0<δ := div_pos hε (by positivity)
    have hδeq : δ*((L:ℝ)+1)=ε := div_mul_cancel₀ ε (by positivity)
    obtain ⟨η,hη,huniform⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous z.continuous) δ hδ
    filter_upwards [(tendsto_order.mp hsize).2 η hη] with n hn
    have hbound := frozen_time_average_error a ha d.amax hb L hL zp hzp
      (s n) (t n) (hst n) δ (fun r hr => by
        have hrT : r∈Icc 0 d.T := ⟨(s n).2.1.trans hr.1.le,hr.2.trans (t n).2.2⟩
        have hcl : (scalarTimeClamp d.T hT r).1=r := scalarTimeClamp_value d.T hT r hrT
        rw [heval]
        apply le_of_lt
        apply huniform
        change |(scalarTimeClamp d.T hT r).1-(s n).1|<η
        rw [hcl,abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
        exact (sub_le_sub_right hr.2 _).trans_lt hn)
    rw [heval] at hbound
    rw [Real.dist_eq,sub_zero]
    apply hbound.trans_lt
    nlinarith
  have havg := hx (fun n => (s n).1) (fun n => (t n).1) hst hsx hxt hsize
  have ht := herror.add havg
  simpa only [sub_add_cancel,zero_add] using ht

end OriginalLSVCoefficientValues
end
end LSV
